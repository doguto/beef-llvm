// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/ReachingDefAnalysis.cpp and llvm/include/llvm/CodeGen/ReachingDefAnalysis.h
using System;
using System.Collections;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// How far away the last write of a register is from an instruction. Instructions are numbered from the start of their block; writes in earlier blocks have
/// negative numbers, by the shortest way.
class ReachingDefs
{
	/// There is no write.
	public const int32 cNone = -(1 << 21);
	/// The function starts with a value in the register.
	const int32 cFunctionLiveIn = -1;

	struct Def
	{
		public int32 mInst;
		/// The write of the same unit before, as its place in mDefs plus one.
		public int32 mPrevious;
	}

	class BlockInfo
	{
		/// The last write of each unit before the block.
		public int32[] mIn ~ delete _;
		/// The last write of each unit counted from the end of the block, once it is known.
		public int32[] mOut ~ delete _;
		public List<Def> mDefs = new .() ~ delete _;
		/// The last write of each unit in the block, as its place in mDefs plus one.
		public int32[] mLast ~ delete _;
		/// Without debug instructions.
		public int32 mNumInsts;
	}

	readonly TargetRegisterInfo mRegisterInfo;
	readonly int mNumUnits;
	BlockInfo[] mBlocks ~ DeleteContainerAndItems!(_);
	Dictionary<MachineInstr, int32> mNumbers = new .() ~ delete _;

	public this(MachineFunction func)
	{
		mRegisterInfo = func.mRegisterInfo;
		mNumUnits = mRegisterInfo.NumRegUnits;
		mBlocks = new .[func.NumBlockIDs];
		for (let step in LoopTraversal.GetOrder(func, .. scope .()))
		{
			if (step.mIsPrimary)
				Visit(step.mBlock);
			else
				Update(step.mBlock);
		}
	}

	void Visit(MachineBasicBlock block)
	{
		let info = mBlocks[block.mNumber] = new BlockInfo();
		info.mIn = new .[mNumUnits];
		info.mLast = new .[mNumUnits];
		for (var def in ref info.mIn)
			def = cNone;
		if (block.mPredecessors.IsEmpty)
		{
			for (let liveIn in block.mLiveIns)
			{
				for (let unit in mRegisterInfo.GetUnits(liveIn.mRegister))
					info.mIn[unit.mUnit] = cFunctionLiveIn;
			}
		}
		for (let pred in block.mPredecessors)
		{
			let incoming = mBlocks[pred.mNumber]?.mOut;
			if (incoming == null)
				continue;
			for (int unit < mNumUnits)
				info.mIn[unit] = Math.Max(info.mIn[unit], incoming[unit]);
		}

		for (let inst in block.Instructions)
		{
			if (inst.IsDebugInstr)
				continue;
			for (let operand in ref inst.mOperands)
			{
				if (!operand.IsReg || !operand.IsDef || !operand.Reg.IsValid)
					continue;
				for (let unit in mRegisterInfo.GetUnits(operand.Reg.Physical))
				{
					var last = ref info.mLast[unit.mUnit];
					if ((last != 0) && (info.mDefs[last - 1].mInst == info.mNumInsts))
						continue;
					info.mDefs.Add(.() { mInst = info.mNumInsts, mPrevious = last });
					last = (.)info.mDefs.Count;
				}
			}
			mNumbers[inst] = info.mNumInsts++;
		}

		info.mOut = new .[mNumUnits];
		for (int unit < mNumUnits)
		{
			let last = (info.mLast[unit] != 0) ? info.mDefs[info.mLast[unit] - 1].mInst : info.mIn[unit];
			info.mOut[unit] = (last == cNone) ? cNone : last - info.mNumInsts;
		}
	}

	/// Predecessors have been visited in the meantime.
	void Update(MachineBasicBlock block)
	{
		let info = mBlocks[block.mNumber];
		for (let pred in block.mPredecessors)
		{
			let incoming = mBlocks[pred.mNumber]?.mOut;
			if (incoming == null)
				continue;
			for (int unit < mNumUnits)
			{
				let def = incoming[unit];
				if ((def == cNone) || (info.mIn[unit] >= def))
					continue;
				info.mIn[unit] = def;
				info.mOut[unit] = Math.Max(info.mOut[unit], def - info.mNumInsts);
			}
		}
	}

	/// The number of the last instruction that writes a part of the register before inst.
	public int32 GetReachingDef(MachineInstr inst, MCRegister register)
	{
		let info = mBlocks[inst.mParent.mNumber];
		let number = mNumbers[inst];
		var result = cNone;
		for (let unit in mRegisterInfo.GetUnits(register))
		{
			var place = info.mLast[unit.mUnit];
			while ((place != 0) && (info.mDefs[place - 1].mInst >= number))
				place = info.mDefs[place - 1].mPrevious;
			result = Math.Max(result, (place != 0) ? info.mDefs[place - 1].mInst : info.mIn[unit.mUnit]);
		}
		return result;
	}

	/// The number of instructions since then.
	public int32 GetClearance(MachineInstr inst, MCRegister register) => mNumbers[inst] - GetReachingDef(inst, register);
}
