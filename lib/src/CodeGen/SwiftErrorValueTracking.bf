// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SwiftErrorValueTracking.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.Support;
using BeefLLVM.ADT;
using BeefLLVM.IR;

namespace BeefLLVM.CodeGen;

/// Keeps the values of swifterror arguments and variables in virtual registers, though loads and stores of the IR access them like memory. This tracks which
/// register has the value at a place, and connects the blocks.
class SwiftErrorValueTracking
{
	struct BlockValue : this(MachineBasicBlock mBlock, Value mValue), IHashable
	{
		public int GetHashCode() => (int)Internal.UnsafeCastToPtr(mBlock) * 31 + (int)Internal.UnsafeCastToPtr(mValue);
	}

	readonly MachineFunction mFunc;
	readonly TargetLowering mTLI;
	/// A map from swifterror value in a basic block to the virtual register it is currently represented by.
	Dictionary<BlockValue, Register> mCurrent = new .() ~ delete _;
	/// A list of upward exposed vreg uses that need to be satisfied by either a
	/// copy def or a phi node at the beginning of the basic block representing
	/// the predecessor(s) swifterror value.
	Dictionary<BlockValue, Register> mUpwardUses = new .() ~ delete _;
	/// The registers that instructions define or use.
	Dictionary<Instruction, Register> mDefs = new .() ~ delete _;
	Dictionary<Instruction, Register> mUses = new .() ~ delete _;
	/// If the function has a swifterror argument, it is the first one.
	List<Value> mValues = new .() ~ delete _;

	/// The argument that is marked swifterror, or null if there is none.
	public Argument mArgument { get; private set; }

	public this(MachineFunction func, TargetLowering tli)
	{
		mFunc = func;
		mTLI = tli;
		if (!tli.SupportSwiftError)
			return;
		mArgument = GetArgument(func.mSource);
		if (mArgument != null)
			mValues.Add(mArgument);
		for (let block in func.mSource.Blocks)
		{
			for (var inst = block.mFirst; inst != null; inst = inst.mNext)
			{
				if ((inst.mOpcode == .Alloca) && IsSwiftError(inst))
					mValues.Add(inst);
			}
		}
	}

	public static bool IsSwiftError(Value value)
	{
		if (let argument = value as Argument)
			return argument.HasAttribute(.SwiftError);
		if (let object = value as AllocaInst)
			return object.mSwiftError;
		return false;
	}

	/// The argument of a function that is marked swifterror, or null.
	public static Argument GetArgument(IRFunction func)
	{
		for (let argument in func.mArgs)
		{
			if (argument.HasAttribute(.SwiftError))
				return argument;
		}
		return null;
	}

	Register CreateRegister() => mFunc.CreateVirtual(mTLI.GetRegClassFor(mTLI.GetPointerTy(mFunc.mSource.mModule.mDataLayout)));

	Register GetRegister(MachineBasicBlock block, Value value)
	{
		let key = BlockValue(block, value);
		if (mCurrent.TryGetValue(key, let known))
			return known;
		// If this is the first use of this swifterror value in this basic block, create a new virtual register.
		// After we processed all basic blocks we will satisfy this "upwards exposed use" by inserting a copy or phi at the beginning of this block.
		let register = CreateRegister();
		mCurrent[key] = register;
		mUpwardUses[key] = register;
		return register;
	}

	public void SetCurrent(MachineBasicBlock block, Value value, Register register) => mCurrent[BlockValue(block, value)] = register;

	/// The register that an instruction gives a new value to.
	public Register GetDef(Instruction inst, MachineBasicBlock block, Value value)
	{
		if (mDefs.TryGetValue(inst, let known))
			return known;
		let register = CreateRegister();
		mDefs[inst] = register;
		SetCurrent(block, value, register);
		return register;
	}

	/// The register that has the value for an instruction.
	public Register GetUse(Instruction inst, MachineBasicBlock block, Value value)
	{
		if (mUses.TryGetValue(inst, let known))
			return known;
		let register = GetRegister(block, value);
		mUses[inst] = register;
		return register;
	}

	/// Create initial definitions of swifterror values in the entry block of the current function. Returns whether there are some.
	public bool CreateEntries(MDNode debugLoc)
	{
		let block = mFunc.FirstBlock;
		bool hasAny = false;
		for (let value in mValues)
		{
			// We will always generate a copy from the argument. It is always used at least by the 'return' of the swifterror.
			if (value == mArgument)
				continue;
			let register = CreateRegister();
			mFunc.Build(block, block.FirstNonPHI, TargetOpcode.IMPLICIT_DEF, debugLoc).Def(register);
			SetCurrent(block, value, register);
			hasAny = true;
		}
		return hasAny;
	}

	/// Propagate assigned swifterror vregs through a function, synthesizing PHI nodes when needed to maintain consistency.
	public void Propagate()
	{
		if (mValues.IsEmpty)
			return;
		let incoming = scope List<(MachineBasicBlock mBlock, Register mRegister)>();
		for (let block in GraphUtils.GetReversePostOrder(mFunc.FirstBlock, .. scope List<MachineBasicBlock>()))
		{
			for (let value in mValues)
			{
				let key = BlockValue(block, value);
				var isUsedUpwards = mUpwardUses.TryGetValue(key, var used);
				// If there is no upwards exposed use and an entry for the swifterror in the def map for this value we don't need to do anything.
				if (!isUsedUpwards && mCurrent.ContainsKey(key))
					continue;
				// Otherwise we either have an upwards exposed use vreg that we need to materialize or need to forward the downward def from predecessors.
				incoming.Clear();
				let visited = scope HashSet<MachineBasicBlock>();
				for (let previous in block.mPredecessors)
				{
					if (!visited.Add(previous))
						continue;
					incoming.Add((mBlock: previous, mRegister: GetRegister(previous, value)));
					// If there was no upwards use in this basic block there is now one: the phi needs to use it self.
					if ((previous == block) && !isUsedUpwards)
					{
						isUsedUpwards = true;
						used = mUpwardUses[key];
					}
				}
				// We need a phi node if we have more than one predecessor with different downward defs.
				bool needsPHI = false;
				for (let from in incoming)
					needsPHI |= from.mRegister != incoming[0].mRegister;
				if (!isUsedUpwards && !needsPHI)
				{
					// Just forward the swifterror vreg from the predecessor(s).
					SetCurrent(block, value, incoming[0].mRegister);
					continue;
				}
				let debugLoc = (value as Instruction)?.DebugLoc;
				if (!needsPHI)
				{
					mFunc.Build(block, block.FirstNonPHI, TargetOpcode.COPY, debugLoc).Def(used).Use(incoming[0].mRegister);
					continue;
				}
				// If there is an upwards exposed use we already have a destination virtual register number otherwise we generate a new one.
				let result = isUsedUpwards ? used : CreateRegister();
				let phi = mFunc.Build(block, block.FirstNonPHI, TargetOpcode.PHI, debugLoc).Def(result);
				for (let from in incoming)
					phi.Use(from.mRegister).Block(from.mBlock);
				if (!isUsedUpwards)
					SetCurrent(block, value, result);
			}
		}
		// Create implicit defs for upward uses from unreachable blocks
		for (let (key, register) in mUpwardUses)
		{
			if (mFunc.mRegInfo.HasNoDefs(register))
				mFunc.Build(key.mBlock, key.mBlock.FirstNonPHI, TargetOpcode.IMPLICIT_DEF, null).Def(register);
		}
	}

	/// Chooses the registers for the instructions from one to the end of its block, so that they can be selected in any order.
	public void Preassign(MachineBasicBlock block, Instruction begin)
	{
		if (mValues.IsEmpty)
			return;
		for (var inst = begin; inst != null; inst = inst.mNext)
		{
			if (let call = inst as CallBase)
			{
				// A call-site with a swifterror argument is both use and def.
				for (int i < call.mNumArgs)
				{
					let value = call.GetOperand(i);
					if (!IsSwiftError(value))
						continue;
					GetUse(inst, block, value);
					GetDef(inst, block, value);
				}
			}
			else if (inst.mOpcode == .Load)
			{
				if (IsSwiftError(inst.GetOperand(0)))
					GetUse(inst, block, inst.GetOperand(0));
			}
			else if (inst.mOpcode == .Store)
			{
				if (IsSwiftError(inst.GetOperand(1)))
					GetDef(inst, block, inst.GetOperand(1));
			}
			// A return in a swiferror returning function is a use.
			else if ((inst.mOpcode == .Ret) && (mArgument != null))
				GetUse(inst, block, mArgument);
		}
	}
}
