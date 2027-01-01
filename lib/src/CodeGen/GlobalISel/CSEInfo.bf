// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/GlobalISel/CSEInfo.cpp
using System;
using System.Collections;
using BeefLLVM.IR;
using BeefLLVM.Support;
using BeefLLVM.MC;
using BeefLLVM.ADT;

namespace BeefLLVM.CodeGen;

/// What makes an instruction the same as another one: its block, its opcode, and its operands with the types of their registers.
class GISelProfile
{
	readonly MachineRegisterInfo mRegInfo;
	List<int> mData = new .() ~ delete _;

	public this(MachineRegisterInfo regInfo)
	{
		mRegInfo = regInfo;
	}

	public struct Key : IHashable
	{
		/// Of the info.
		public int[] mData;

		public int GetHashCode()
		{
			int hash = 17;
			for (let value in mData)
				hash = (hash &* 31) ^ ((value &* 0x1E3779B97F4A7C15) >> 7);
			return hash;
		}

		public static bool operator==(Self a, Self b)
		{
			if (a.mData.Count != b.mData.Count)
				return false;
			return Internal.MemCmp(a.mData.Ptr, b.mData.Ptr, a.mData.Count * sizeof(int)) == 0;
		}
	}

	public int[] CopyData()
	{
		let result = new int[mData.Count];
		mData.CopyTo(result);
		return result;
	}

	static int Address(Object object) => (int)Internal.UnsafeCastToPtr(object);

	/// Whatever it is made of, it starts with this.
	public void Start(MachineBasicBlock block, int opcode)
	{
		mData.Add(Address(block));
		mData.Add(opcode);
	}

	public void AddType(LLT type)
	{
		mData.Add(type.GetHashCode());
		mData.Add(type.ScalarBits);
	}

	public void AddType(TargetRegisterClass regClass) => mData.Add(Address(regClass));

	public void AddType(VRegAttrs attributes)
	{
		AddType(attributes.mTy);
		if (attributes.mBank != null)
			mData.Add(Address(attributes.mBank));
		else if (attributes.mClass != null)
			mData.Add(Address(attributes.mClass));
	}

	public void AddImmediate(int64 value) => mData.Add(value);
	public void AddFlags(MachineInstr.Flags flags)
	{
		if (flags != .None)
			mData.Add((int)flags);
	}

	public void AddRegister(Register register) => AddType(mRegInfo.GetAttributes(register));

	public void AddOperand(MachineOperand operand)
	{
		switch (operand.mKind)
		{
		case .Register:
			if (!operand.IsDef)
				mData.Add(operand.Reg.mID);
			AddRegister(operand.Reg);
		case .Immediate: mData.Add(operand.Imm);
		case .CImmediate: mData.Add(Address(operand.CImm));
		case .FPImmediate: mData.Add(Address(operand.FPImm));
		case .Predicate: mData.Add(operand.Index);
		default: Runtime.FatalError("Unhandled operand type");
		}
	}

	public void AddInstr(MachineInstr inst)
	{
		Start(inst.mParent, inst.Opcode);
		for (let operand in inst.mOperands)
			AddOperand(operand);
		AddFlags(inst.mFlags & MachineInstr.cAllMath);
	}
}

/// Finds instructions that compute the same as another one in the same block. The builder with CSE uses them again.
class GISelCSEInfo : GISelChangeObserver
{
	class Node
	{
		public MachineInstr mInst;
		public int[] mData ~ delete _;
	}

	Dictionary<GISelProfile.Key, Node> mNodes = new .() ~ delete _;
	Dictionary<MachineInstr, Node> mByInst = new .() ~ DeleteDictionaryAndValues!(_);
	/// Instructions that are new or have changed. They get into the table when it is asked, because new ones do not have their operands at first.
	GISelWorkList mTemporary = new .() ~ delete _;
	/// Without optimization only constants are shared.
	bool mIsFull;
	bool mHandlingRecorded;

	public this(MachineFunction func, bool isFull)
	{
		mIsFull = isFull;
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				if (ShouldCSE(inst.Opcode))
					Insert(inst);
			}
		}
	}

	public static bool IsFullFor(CodeGenOptLevel level) => level != .None;

	public bool ShouldCSE(int opcode)
	{
		switch (opcode)
		{
		case TargetOpcode.G_CONSTANT, TargetOpcode.G_FCONSTANT, TargetOpcode.G_IMPLICIT_DEF:
			return true;
		case TargetOpcode.G_ADD, TargetOpcode.G_AND, TargetOpcode.G_ASHR, TargetOpcode.G_LSHR, TargetOpcode.G_MUL, TargetOpcode.G_OR, TargetOpcode.G_SHL,
			TargetOpcode.G_SUB, TargetOpcode.G_XOR, TargetOpcode.G_UDIV, TargetOpcode.G_SDIV, TargetOpcode.G_UREM, TargetOpcode.G_SREM, TargetOpcode.G_ZEXT,
			TargetOpcode.G_SEXT, TargetOpcode.G_ANYEXT, TargetOpcode.G_UNMERGE_VALUES, TargetOpcode.G_TRUNC, TargetOpcode.G_PTR_ADD, TargetOpcode.G_EXTRACT,
			TargetOpcode.G_SELECT, TargetOpcode.G_BUILD_VECTOR, TargetOpcode.G_BUILD_VECTOR_TRUNC, TargetOpcode.G_SEXT_INREG, TargetOpcode.G_FADD,
			TargetOpcode.G_FSUB, TargetOpcode.G_FMUL, TargetOpcode.G_FDIV, TargetOpcode.G_FABS, TargetOpcode.G_FMAXNUM, TargetOpcode.G_FMINNUM,
			TargetOpcode.G_FMAXNUM_IEEE, TargetOpcode.G_FMINNUM_IEEE:
			return mIsFull;
		default:
			return false;
		}
	}

	/// Puts an instruction into the table unless there is one like it.
	public void Insert(MachineInstr inst)
	{
		mTemporary.Remove(inst);
		let profile = scope GISelProfile(inst.RegInfo);
		profile.AddInstr(inst);
		let data = profile.CopyData();
		if (mNodes.ContainsKey(.() { mData = data }))
		{
			delete data;
			return;
		}
		let node = new Node();
		node.mInst = inst;
		node.mData = data;
		mNodes[.() { mData = data }] = node;
		mByInst[inst] = node;
	}

	void Forget(MachineInstr inst)
	{
		if (mByInst.GetAndRemove(inst) case .Ok(let entry))
		{
			GISelProfile.Key key = .() { mData = entry.value.mData };
			mNodes.Remove(key);
			delete entry.value;
		}
	}

	/// The instruction with the profile, or null.
	public MachineInstr Find(GISelProfile profile)
	{
		HandleRecordedInsts();
		let data = profile.CopyData();
		defer delete data;
		return mNodes.TryGetValue(.() { mData = data }, let node) ? node.mInst : null;
	}

	/// Stops tracking an instruction.
	public void HandleRemoveInst(MachineInstr inst)
	{
		Forget(inst);
		mTemporary.Remove(inst);
	}

	void HandleRecordedInsts()
	{
		if (mHandlingRecorded)
			return;
		mHandlingRecorded = true;
		while (!mTemporary.IsEmpty)
		{
			let inst = mTemporary.Pop();
			Forget(inst);
			Insert(inst);
		}
		mHandlingRecorded = false;
	}

	public override void ErasingInstr(MachineInstr inst) => HandleRemoveInst(inst);

	public override void CreatedInstr(MachineInstr inst)
	{
		if (ShouldCSE(inst.Opcode))
			mTemporary.Insert(inst);
	}

	public override void ChangingInstr(MachineInstr inst)
	{
		ErasingInstr(inst);
		CreatedInstr(inst);
	}

	public override void ChangedInstr(MachineInstr inst) => ChangingInstr(inst);
}
