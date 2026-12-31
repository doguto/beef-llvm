// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/CFIInstrInserter.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// Unwind information goes through the code from the top to the bottom, not along the branches. Where a block starts with other rules than the one in front
/// of it has ended with, this adds instructions that set them.
class CFIInstrInserter
{
	class Info
	{
		public int64 mInOffset, mOutOffset;
		/// DWARF numbers.
		public int mInRegister, mOutRegister;
		public BitVector mInSaved = new .() ~ delete _;
		public BitVector mOutSaved = new .() ~ delete _;
		public bool mIsDone;
	}

	readonly MachineFunction mFunc;
	/// By block number.
	readonly Info[] mInfos ~ DeleteContainerAndItems!(_);
	/// The rule with the place of each saved register, which is the same in the whole function.
	Dictionary<int, (MCCFIInstruction.OpType mOperation, int64 mPlace)> mPlaces = new .() ~ delete _;

	this(MachineFunction func)
	{
		mFunc = func;
		mInfos = new .[func.NumBlockIDs];
		let lowering = func.mFrameLowering;
		let register = func.mRegisterInfo.GetDwarfRegNum(lowering.InitialCFARegister);
		for (let block in func.Blocks)
			mInfos[block.mNumber] = new Info() { mInOffset = lowering.InitialCFAOffset, mOutOffset = lowering.InitialCFAOffset, mInRegister = register, mOutRegister = register };
	}

	static void Set(BitVector bits, int index, bool value)
	{
		if (index >= bits.Count)
			bits.Resize(index + 1);
		if (value)
			bits.Add(index);
		else
			bits.Remove(index);
	}

	static bool Has(BitVector bits, int index) => (index < bits.Count) && bits[index];

	void ComputeOutgoing(MachineBasicBlock block)
	{
		let info = mInfos[block.mNumber];
		info.mOutOffset = info.mInOffset;
		info.mOutRegister = info.mInRegister;
		info.mIsDone = true;
		let saved = scope BitVector();
		let restored = scope BitVector();
		for (let inst in block.Instructions)
		{
			if (!inst.IsCFIInstruction)
				continue;
			let rule = mFunc.mFrameInstructions[inst[0].Index];
			(MCCFIInstruction.OpType mOperation, int64 mPlace) place = default;
			switch (rule.mOperation)
			{
			case .DefCfaRegister:
				info.mOutRegister = rule.mRegister;
				continue;
			case .DefCfaOffset:
				info.mOutOffset = rule.mOffset;
				continue;
			case .AdjustCfaOffset:
				info.mOutOffset += rule.mOffset;
				continue;
			case .DefCfa:
				info.mOutRegister = rule.mRegister;
				info.mOutOffset = rule.mOffset;
				continue;
			case .Restore:
				Set(restored, rule.mRegister, true);
				continue;
			case .Offset: place = (.Offset, rule.mOffset);
			case .RelOffset: place = (.Offset, rule.mOffset - info.mOutOffset);
			case .Register: place = (.Register, rule.mRegister2);
			// Upstream does not follow the other ones either.
			default: continue;
			}
			if (mPlaces.TryGetValue(rule.mRegister, let old))
			{
				if (old != place)
					Runtime.FatalError("Different saved locations for the same CSR");
			}
			else
				mPlaces[rule.mRegister] = place;
			Set(saved, rule.mRegister, true);
		}
		for (let register in info.mInSaved)
			Set(info.mOutSaved, register, true);
		for (let register in saved)
			Set(info.mOutSaved, register, true);
		for (let register in restored)
			Set(info.mOutSaved, register, false);
	}

	void Compute()
	{
		let stack = scope List<MachineBasicBlock>();
		stack.Add(mFunc.FirstBlock);
		while (!stack.IsEmpty)
		{
			let block = stack.PopBack();
			let info = mInfos[block.mNumber];
			ComputeOutgoing(block);
			for (let successor in block.mSuccessors)
			{
				let next = mInfos[successor.mNumber];
				if (next.mIsDone)
					continue;
				next.mInOffset = info.mOutOffset;
				next.mInRegister = info.mOutRegister;
				next.mInSaved.Clear();
				for (let register in info.mOutSaved)
					Set(next.mInSaved, register, true);
				stack.Add(successor);
			}
		}
	}

	void Insert()
	{
		var previous = mInfos[mFunc.FirstBlock.mNumber];
		for (let block in mFunc.Blocks)
		{
			if (block.IsEntry)
				continue;
			if (block.mIsBeginSection)
				Runtime.FatalError("cfi-instr-inserter: sections for basic blocks are not supported yet");
			let info = mInfos[block.mNumber];
			let place = block.mFirst;
			let debugLoc = MachineBasicBlock.FindDebugLoc(place);
			void Add(MCCFIInstruction rule) => mFunc.Build(block, place, TargetOpcode.CFI_INSTRUCTION, debugLoc).Add(.CFI(mFunc.AddFrameInst(rule)));

			let hasOtherOffset = previous.mOutOffset != info.mInOffset;
			let hasOtherRegister = previous.mOutRegister != info.mInRegister;
			if (hasOtherOffset || hasOtherRegister)
				Add(new .(!hasOtherRegister ? .DefCfaOffset : hasOtherOffset ? .DefCfa : .DefCfaRegister)
					{ mRegister = hasOtherRegister ? info.mInRegister : 0, mOffset = hasOtherOffset ? info.mInOffset : 0 });
			for (let register in previous.mOutSaved)
			{
				if (!Has(info.mInSaved, register))
					Add(new .(.Restore) { mRegister = register });
			}
			for (let register in info.mInSaved)
			{
				if (Has(previous.mOutSaved, register))
					continue;
				let (operation, value) = mPlaces[register];
				Add((operation == .Offset) ? new .(.Offset) { mRegister = register, mOffset = value } : new .(.Register) { mRegister = register, mRegister2 = value });
			}
			previous = info;
		}
	}

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		if (!func.NeedsFrameMoves)
			return;
		let inserter = scope CFIInstrInserter(func);
		inserter.Compute();
		inserter.Insert();
	}
}
