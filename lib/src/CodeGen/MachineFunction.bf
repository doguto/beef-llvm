// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/{MachineFunction,MachineBasicBlock,MachineRegisterInfo,MachineFrameInfo}.cpp
using System;
using System.Collections;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

class MachineBasicBlock : IHashable, IGraphNode<MachineBasicBlock>
{
	public MachineFunction mFunc;
	/// Position in the function, assigned by MachineFunction.RenumberBlocks.
	public int mNumber;
	/// The block this was made from; null for blocks without a counterpart.
	public BasicBlock mSource;
	public MachineInstr mFirst;
	public MachineInstr mLast;
	/// Each successor once.
	public List<MachineBasicBlock> mSuccessors = new .() ~ delete _;
	public List<MachineBasicBlock> mPredecessors = new .() ~ delete _;
	/// Physical registers that have a value at the start.
	public List<MCRegister> mLiveIns = new .() ~ delete _;
	public bool mIsLandingPad;
	public uint64 mAlign = 1;

	public ~this()
	{
		var inst = mFirst;
		while (inst != null)
		{
			let next = inst.mNext;
			delete inst;
			inst = next;
		}
	}

	public int GetHashCode() => (int)Internal.UnsafeCastToPtr(this) >> 4;

	public void AddSuccessor(MachineBasicBlock block)
	{
		if (mSuccessors.Contains(block))
			return;
		mSuccessors.Add(block);
		block.mPredecessors.Add(this);
	}

	/// Hands all successors to a block that ends the way this one did.
	public void MoveSuccessorsTo(MachineBasicBlock block)
	{
		for (let successor in mSuccessors)
		{
			successor.mPredecessors.Remove(this);
			block.AddSuccessor(successor);
		}
		mSuccessors.Clear();
	}

	public void GetSuccessors(List<MachineBasicBlock> successors) => successors.AddRange(mSuccessors);
	public void GetPredecessors(List<MachineBasicBlock> predecessors) => predecessors.AddRange(mPredecessors);
	public void PrintName(String strBuffer) => strBuffer.AppendF($"%bb.{mNumber}");

	/// Inserts before an instruction, or at the end if that is null.
	public void Insert(MachineInstr inst, MachineInstr before = null)
	{
		inst.mParent = this;
		inst.mNext = before;
		inst.mPrev = (before != null) ? before.mPrev : mLast;
		if (inst.mPrev != null)
			inst.mPrev.mNext = inst;
		else
			mFirst = inst;
		if (before != null)
			before.mPrev = inst;
		else
			mLast = inst;
	}

	public void Remove(MachineInstr inst)
	{
		if (inst.mPrev != null)
			inst.mPrev.mNext = inst.mNext;
		else
			mFirst = inst.mNext;
		if (inst.mNext != null)
			inst.mNext.mPrev = inst.mPrev;
		else
			mLast = inst.mPrev;
		inst.mParent = null;
	}

	/// The first of the instructions that leave the block, or null.
	public MachineInstr FirstTerminator
	{
		get
		{
			MachineInstr result = null;
			for (var inst = mLast; (inst != null) && inst.mDesc.IsTerminator; inst = inst.mPrev)
				result = inst;
			return result;
		}
	}
}

/// Walks a block. The current instruction may be erased.
struct MachineInstrEnumerator : IEnumerator<MachineInstr>, IEnumerable<MachineInstr>
{
	MachineInstr mNext;

	public this(MachineBasicBlock block)
	{
		mNext = block.mFirst;
	}

	public Self GetEnumerator() => this;

	public Result<MachineInstr> GetNext() mut
	{
		if (mNext == null)
			return .Err;
		let inst = mNext;
		mNext = inst.mNext;
		return inst;
	}
}

extension MachineBasicBlock
{
	public MachineInstrEnumerator Instructions => .(this);
}

/// Something in the stack frame.
struct FrameObject
{
	public int64 mSize;
	public uint64 mAlign;
	/// Relative to the stack pointer before the call pushed the return address.
	public int64 mOffset;
	/// Has its place from the start, like arguments.
	public bool mIsFixed;
	/// Nothing in the function writes it.
	public bool mIsImmutable;
	/// Made for a spilled register.
	public bool mIsSpillSlot;
	/// IR may have a pointer to it.
	public bool mIsAliased;
}

class MachineFunction
{
	public readonly IRFunction mSource;
	public readonly MCContext mContext;
	public readonly MCInstrInfo mInstrInfo;
	public readonly MCRegisterInfo mRegisterInfo;
	public int mNumber;
	/// In the order they are emitted.
	public List<MachineBasicBlock> mBlocks = new .() ~ DeleteContainerAndItems!(_);
	/// The class of each virtual register.
	public List<MCRegisterClass> mVirtualRegisters = new .() ~ delete _;
	public List<FrameObject> mFrameObjects = new .() ~ delete _;
	public List<List<MachineBasicBlock>> mJumpTables = new .() ~ DeleteContainerAndItems!(_);
	// Exceptions
	public List<LandingPadInfo> mLandingPads = new .() ~ DeleteContainerAndItems!(_);
	/// The types that landing pads catch; null stands for all of them.
	public List<GlobalValue> mTypeInfos = new .() ~ delete _;
	/// Lists of types, each ended by 0.
	public List<int> mFilterIDs = new .() ~ delete _;
	List<int> mFilterEnds = new .() ~ delete _;
	/// The pseudo instruction for labels.
	public uint16 mLabelOpcode;

	public LandingPadInfo GetLandingPad(MachineBasicBlock block)
	{
		for (let pad in mLandingPads)
		{
			if (pad.mBlock == block)
				return pad;
		}
		let pad = new LandingPadInfo();
		pad.mBlock = block;
		mLandingPads.Add(pad);
		return pad;
	}

	public int GetTypeID(GlobalValue typeInfo)
	{
		let index = mTypeInfos.IndexOf(typeInfo);
		if (index >= 0)
			return index + 1;
		mTypeInfos.Add(typeInfo);
		return mTypeInfos.Count;
	}

	/// Filters that are the tail of a known filter share its place.
	public int GetFilterID(List<int> types)
	{
		for (let end in mFilterEnds)
		{
			let start = end - types.Count;
			if (start < 0)
				continue;
			bool isSame = true;
			for (int i < types.Count)
				isSame &= mFilterIDs[start + i] == types[i];
			if (isSame)
				return -(1 + start);
		}
		let id = -(1 + mFilterIDs.Count);
		mFilterIDs.AddRange(types);
		mFilterEnds.Add(mFilterIDs.Count);
		mFilterIDs.Add(0);
		return id;
	}

	/// Names of library functions.
	public List<String> mStrings = new .() ~ DeleteContainerAndItems!(_);
	/// Memory that lives as long as the function.
	public BumpAllocator mAlloc = new .() ~ delete _;
	public PseudoSourceValueManager mPseudoSourceValues = new .() ~ delete _;

	public MachineMemOperand CreateMemOperand(MachinePointerInfo pointer, MachineMemOperand.Flags flags, LLT type, uint64 baseAlign, AAMDNodes aaInfo = default,
		MDNode ranges = null, String syncScope = null, AtomicOrdering ordering = .NotAtomic, AtomicOrdering failureOrdering = .NotAtomic) =>
		new:mAlloc MachineMemOperand(pointer, flags, type, baseAlign, aaInfo, ranges, syncScope, ordering, failureOrdering);

	public bool IsImmutableObject(int frameIndex) => mFrameObjects[frameIndex].mIsImmutable;
	public bool IsSpillSlotObject(int frameIndex) => mFrameObjects[frameIndex].mIsSpillSlot;
	public bool IsAliasedObject(int frameIndex) => mFrameObjects[frameIndex].mIsAliased;

	/// The stack pointer changes at run time, so that the frame has to be addressed another way.
	public bool mHasVariableSizedObjects;
	public bool mHasFramePointer;
	public bool mHasCalls;
	/// Largest space needed for the arguments of a call.
	public int64 mMaxCallFrameSize;
	/// Callee-saved registers that are used.
	public List<MCRegister> mSavedRegisters = new .() ~ delete _;

	public this(IRFunction source, MCContext context, MCInstrInfo instrInfo, MCRegisterInfo registerInfo)
	{
		mSource = source;
		mContext = context;
		mInstrInfo = instrInfo;
		mRegisterInfo = registerInfo;
	}

	/// Adds a block after another one, or at the end.
	public MachineBasicBlock AddBlock(BasicBlock source = null, MachineBasicBlock after = null)
	{
		let block = new MachineBasicBlock();
		block.mFunc = this;
		block.mSource = source;
		mBlocks.Insert((after != null) ? mBlocks.IndexOf(after) + 1 : mBlocks.Count, block);
		return block;
	}

	public void RenumberBlocks()
	{
		for (let block in mBlocks)
			block.mNumber = @block.Index;
	}

	public Register CreateVirtual(MCRegisterClass regClass)
	{
		mVirtualRegisters.Add(regClass);
		return .Virtual(mVirtualRegisters.Count - 1);
	}

	public MCRegisterClass GetClass(Register register) => mVirtualRegisters[register.VirtualIndex];

	/// Whether the stack pointer may be aligned more than on entry.
	public bool mIsStackRealignable = true;

	public int CreateFrameObject(int64 size, uint64 alignment)
	{
		mFrameObjects.Add(.() { mSize = size, mAlign = alignment });
		return mFrameObjects.Count - 1;
	}

	/// An object the caller put at an offset from the stack pointer before the call.
	public int CreateFixedObject(int64 size, int64 offset)
	{
		mFrameObjects.Add(.() { mSize = size, mAlign = 1, mOffset = offset, mIsFixed = true });
		return mFrameObjects.Count - 1;
	}

	/// A new instruction with the implicit operands of its opcode.
	public MachineInstr CreateInstr(int opcode)
	{
		let inst = new MachineInstr(mInstrInfo.Get(opcode));
		inst.AddImplicitOperands();
		return inst;
	}

	public MachineInstr Build(MachineBasicBlock block, MachineInstr before, int opcode)
	{
		let inst = CreateInstr(opcode);
		block.Insert(inst, before);
		return inst;
	}

	/// For debugging, close to upstream's MIR.
	public override void ToString(String strBuffer)
	{
		void AppendRegister(Register register, int subReg)
		{
			if (register.IsVirtual)
				strBuffer.AppendF($"%{register.VirtualIndex}:{GetClass(register).mName}");
			else
				strBuffer.AppendF($"${register.IsValid ? mRegisterInfo.GetName(register.Physical) : "noreg"}");
			if (subReg != 0)
				strBuffer.AppendF($".{mRegisterInfo.GetSubRegIndexInfo(subReg).mName}");
		}

		RenumberBlocks();
		strBuffer.AppendF($"# Machine code for function {mSource.Name}:\n");
		for (let block in mBlocks)
		{
			strBuffer.AppendF($"bb.{block.mNumber}:");
			for (let successor in block.mSuccessors)
				strBuffer.AppendF($" ->%bb.{successor.mNumber}");
			strBuffer.Append('\n');
			for (let inst in block.Instructions)
			{
				strBuffer.AppendF($"  {inst.mSlot}\t{mInstrInfo.GetName(inst.Opcode)}");
				for (let operand in ref inst.mOperands)
				{
					strBuffer.Append((@operand.Index == 0) ? " " : ", ");
					if (operand.mIsImplicit)
						strBuffer.Append(operand.mIsDef ? "implicit-def " : "implicit ");
					else if (operand.mIsDef)
						strBuffer.Append("def ");
					switch (operand.mKind)
					{
					case .Register: AppendRegister(operand.mReg, operand.mSubReg);
					case .Immediate: strBuffer.AppendF($"{operand.mImm}");
					case .Block: operand.Block.PrintName(strBuffer);
					case .FrameIndex: strBuffer.AppendF($"%stack.{operand.FrameIndex}+{operand.mImm}");
					case .Global: strBuffer.AppendF($"@{((GlobalValue)operand.mObject).Name}+{operand.mImm}");
					case .ExternalSymbol: strBuffer.AppendF($"&{(String)operand.mObject}");
					case .Symbol: strBuffer.AppendF($"<{((MCSymbol)operand.mObject).mName}>");
					case .JumpTable: strBuffer.AppendF($"%jump-table.{operand.mImm}");
					case .RegisterMask: strBuffer.Append("<regmask>");
					case .Asm: strBuffer.Append("<asm>");
					}
				}
				strBuffer.Append('\n');
			}
		}
	}
}
