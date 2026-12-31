// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/MachineSSAUpdater.cpp and llvm/include/llvm/Transforms/Utils/SSAUpdaterImpl.h
using System;
using System.Collections;

namespace BeefLLVM.CodeGen;

/// Finds out which value of a variable with several definitions reaches a place, and adds PHI instructions for that.
class MachineSSAUpdater
{
	class BlockInfo
	{
		public MachineBasicBlock mBlock;
		/// The value at the end of the block, once known.
		public Register mValue;
		/// The block whose value reaches the end of this one.
		public BlockInfo mDef;
		/// Position in postorder. During the walk 0 means not reached, -1 queued and -2 on the current path.
		public int mNumber;
		public BlockInfo mIDom;
		public List<BlockInfo> mPreds = new .() ~ delete _;
		/// The existing PHI that would stand for the value here, while it is being checked.
		public MachineInstr mTag;

		public this(MachineBasicBlock block, Register value)
		{
			mBlock = block;
			mValue = value;
			if (value.IsValid)
				mDef = this;
		}
	}

	MachineFunction mFunc;
	MachineRegisterInfo mRegInfo;
	/// Values at the ends of blocks.
	Dictionary<MachineBasicBlock, Register> mAvailable = new .() ~ delete _;
	/// New registers are like this one.
	Register mVariable;
	/// New PHI instructions are appended when this is set.
	List<MachineInstr> mInserted;

	// State of one query.
	Dictionary<MachineBasicBlock, BlockInfo> mInfos = new .() ~ delete _;
	List<BlockInfo> mOwned = new .() ~ DeleteContainerAndItems!(_);

	public this(MachineFunction func, List<MachineInstr> inserted = null)
	{
		mFunc = func;
		mRegInfo = func.mRegInfo;
		mInserted = inserted;
	}

	/// Starts over with a new variable.
	public void Initialize(Register variable)
	{
		mAvailable.Clear();
		mVariable = variable;
	}

	public void AddAvailableValue(MachineBasicBlock block, Register value) => mAvailable[block] = value;
	public bool HasValueForBlock(MachineBasicBlock block) => mAvailable.ContainsKey(block);
	Register FindValue(MachineBasicBlock block) => mAvailable.TryGetValue(block, let value) ? value : .None;

	MachineInstr InsertDef(int opcode, MachineBasicBlock block, MachineInstr before) =>
		mFunc.Build(block, before, opcode, null).Def(mRegInfo.Clone(mVariable));

	/// The value where the block starts, for uses in front of a definition in the same block. With onlyExisting the result is none if there is no register
	/// with the value.
	public Register GetValueInMiddleOfBlock(MachineBasicBlock block, bool onlyExisting = false)
	{
		if (!HasValueForBlock(block))
			return GetValueAtEndOfBlock(block, onlyExisting);
		if (block.mPredecessors.IsEmpty)
			return onlyExisting ? .None : InsertDef(TargetOpcode.IMPLICIT_DEF, block, block.FirstTerminator)[0].Reg;
		let values = scope List<Register>();
		bool isSingular = true;
		for (let pred in block.mPredecessors)
		{
			values.Add(GetValueAtEndOfBlock(pred, onlyExisting));
			isSingular &= values.Back == values[0];
		}
		if (isSingular && values[0].IsValid)
			return values[0];
		let existing = FindIdenticalPHI(block, values);
		if (existing.IsValid || onlyExisting)
			return existing;
		let phi = InsertDef(TargetOpcode.PHI, block, block.mFirst);
		for (let pred in block.mPredecessors)
			phi.Use(values[@pred.Index]).Block(pred);
		mInserted?.Add(phi);
		return phi[0].Reg;
	}

	static Register FindIdenticalPHI(MachineBasicBlock block, List<Register> values)
	{
		if ((block.mFirst == null) || !block.mFirst.IsPHI)
			return .None;
		let wanted = scope Dictionary<MachineBasicBlock, Register>();
		for (let pred in block.mPredecessors)
			wanted[pred] = values[@pred.Index];
		for (let phi in block.PHIs)
		{
			bool isSame = true;
			for (int i = 1; isSame && (i < phi.NumOperands); i += 2)
				isSame = wanted.TryGetValue(phi[i + 1].Block, let value) && (value == phi[i].Reg);
			if (isSame)
				return phi[0].Reg;
		}
		return .None;
	}

	/// Points a use at the value that reaches it. Uses behind a definition in their block must be handled by the caller.
	public void RewriteUse(MachineOperand* use)
	{
		let user = use.mParent;
		Register value;
		if (user.IsPHI)
			value = GetValueAtEndOfBlock(user[user.IndexOf(use) + 1].Block);
		else
			value = GetValueInMiddleOfBlock(user.mParent);
		// A use can need a smaller class than the value has.
		let regClass = mRegInfo.GetClass(mVariable);
		if (value.IsValid && (regClass != null) && (mRegInfo.ConstrainClass(value, regClass) == null))
			value = InsertDef(TargetOpcode.COPY, user.mParent, user.mParent.FirstNonPHI).Use(value)[0].Reg;
		use.Reg = value;
	}

	/// The value at the end of the block, creating PHI instructions on the way as needed.
	public Register GetValueAtEndOfBlock(MachineBasicBlock block, bool onlyExisting = false)
	{
		let known = FindValue(block);
		if (known.IsValid || onlyExisting)
			return known;
		mInfos.Clear();
		ClearAndDeleteItems!(mOwned);
		let blocks = scope List<BlockInfo>();
		let entry = BuildBlockList(block, blocks);
		if (blocks.IsEmpty)
			// Nothing defined reaches the block.
			return AddUndefined(block);
		FindDominators(blocks, entry);
		FindPHIPlacement(blocks);
		FindAvailableValues(blocks);
		return mInfos[block].mDef.mValue;
	}

	Register AddUndefined(MachineBasicBlock block)
	{
		let value = InsertDef(TargetOpcode.IMPLICIT_DEF, block, block.FirstNonPHI)[0].Reg;
		mAvailable[block] = value;
		return value;
	}

	BlockInfo CreateInfo(MachineBasicBlock block, Register value)
	{
		let info = new BlockInfo(block, value);
		mOwned.Add(info);
		if (block != null)
			mInfos[block] = info;
		return info;
	}

	/// Collects the blocks between block and the definitions that reach it, in postorder from the definitions. Returns an artificial entry in front of all
	/// definitions.
	BlockInfo BuildBlockList(MachineBasicBlock block, List<BlockInfo> blocks)
	{
		let roots = scope List<BlockInfo>();
		let work = scope List<BlockInfo>();
		work.Add(CreateInfo(block, .None));
		while (!work.IsEmpty)
		{
			let info = work.PopBack();
			for (let pred in info.mBlock.mPredecessors)
			{
				if (mInfos.TryGetValue(pred, let seen))
				{
					info.mPreds.Add(seen);
					continue;
				}
				let predInfo = CreateInfo(pred, FindValue(pred));
				info.mPreds.Add(predInfo);
				(predInfo.mValue.IsValid ? roots : work).Add(predInfo);
			}
		}

		let entry = CreateInfo(null, .None);
		int number = 1;
		while (!roots.IsEmpty)
		{
			let info = roots.PopBack();
			info.mIDom = entry;
			info.mNumber = -1;
			work.Add(info);
		}
		while (!work.IsEmpty)
		{
			let info = work.Back;
			if (info.mNumber == -2)
			{
				info.mNumber = number++;
				if (!info.mValue.IsValid)
					blocks.Add(info);
				work.PopBack();
				continue;
			}
			info.mNumber = -2;
			for (let successor in info.mBlock.mSuccessors)
			{
				if (!mInfos.TryGetValue(successor, let next) || (next.mNumber != 0))
					continue;
				next.mNumber = -1;
				work.Add(next);
			}
		}
		entry.mNumber = number;
		return entry;
	}

	static BlockInfo Intersect(BlockInfo first, BlockInfo second)
	{
		var a = first, b = second;
		while (a != b)
		{
			while (a.mNumber < b.mNumber)
			{
				a = a.mIDom;
				if (a == null)
					return b;
			}
			while (b.mNumber < a.mNumber)
			{
				b = b.mIDom;
				if (b == null)
					return a;
			}
		}
		return a;
	}

	void FindDominators(List<BlockInfo> blocks, BlockInfo entry)
	{
		bool changed;
		repeat
		{
			changed = false;
			for (int i = blocks.Count - 1; i >= 0; i--)
			{
				let info = blocks[i];
				BlockInfo dom = null;
				for (let pred in info.mPreds)
				{
					if (pred.mNumber == 0)
					{
						// No definition reaches this predecessor.
						pred.mValue = AddUndefined(pred.mBlock);
						pred.mDef = pred;
						pred.mNumber = entry.mNumber++;
					}
					dom = (dom == null) ? pred : Intersect(dom, pred);
				}
				if ((dom != null) && (dom != info.mIDom))
				{
					info.mIDom = dom;
					changed = true;
				}
			}
		}
		while (changed);
	}

	static bool IsDefInFrontier(BlockInfo pred, BlockInfo dom)
	{
		for (var info = pred; info != dom; info = info.mIDom)
		{
			if (info.mDef == info)
				return true;
		}
		return false;
	}

	void FindPHIPlacement(List<BlockInfo> blocks)
	{
		bool changed;
		repeat
		{
			changed = false;
			for (int i = blocks.Count - 1; i >= 0; i--)
			{
				let info = blocks[i];
				if (info.mDef == info)
					continue;
				var def = info.mIDom.mDef;
				for (let pred in info.mPreds)
				{
					if (IsDefInFrontier(pred, info.mIDom))
					{
						def = info;
						break;
					}
				}
				if (def != info.mDef)
				{
					info.mDef = def;
					changed = true;
				}
			}
		}
		while (changed);
	}

	/// Uses the value of the predecessors when they all have the same.
	bool FindSingularValue(BlockInfo info)
	{
		if (info.mPreds.IsEmpty)
			return false;
		let singular = info.mPreds[0].mDef.mValue;
		if (!singular.IsValid)
			return false;
		for (let pred in info.mPreds)
		{
			if (pred.mDef.mValue != singular)
				return false;
		}
		mAvailable[info.mBlock] = singular;
		info.mValue = singular;
		info.mDef = info.mPreds[0].mDef;
		return true;
	}

	void FindAvailableValues(List<BlockInfo> blocks)
	{
		for (let info in blocks)
		{
			if ((info.mDef != info) || FindSingularValue(info))
				continue;
			FindExistingPHI(info.mBlock);
			if (info.mValue.IsValid)
				continue;
			info.mValue = InsertDef(TargetOpcode.PHI, info.mBlock, info.mBlock.mFirst)[0].Reg;
			mAvailable[info.mBlock] = info.mValue;
		}
		for (int i = blocks.Count - 1; i >= 0; i--)
		{
			let info = blocks[i];
			if (info.mDef != info)
			{
				mAvailable[info.mBlock] = info.mDef.mValue;
				continue;
			}
			let phi = mRegInfo.GetVirtualDef(info.mValue);
			if ((phi == null) || !phi.IsPHI || (phi.NumOperands > 1))
				continue;
			for (let pred in info.mPreds)
				phi.Use(pred.mDef.mValue).Block(pred.mBlock);
			mInserted?.Add(phi);
		}
	}

	void FindExistingPHI(MachineBasicBlock block)
	{
		let tagged = scope List<BlockInfo>();
		for (let phi in block.PHIs)
		{
			let matches = MatchesPHI(phi, tagged);
			for (let info in tagged)
			{
				if (matches)
				{
					info.mValue = info.mTag[0].Reg;
					mAvailable[info.mBlock] = info.mValue;
				}
				info.mTag = null;
			}
			if (matches)
				break;
			tagged.Clear();
		}
	}

	/// Whether the PHI, together with others it refers to, is what would be created.
	bool MatchesPHI(MachineInstr start, List<BlockInfo> tagged)
	{
		let work = scope List<MachineInstr>();
		void Tag(BlockInfo info, MachineInstr phi)
		{
			info.mTag = phi;
			tagged.Add(info);
			work.Add(phi);
		}
		Tag(mInfos[start.mParent], start);
		while (!work.IsEmpty)
		{
			let phi = work.PopBack();
			for (int i = 1; i < phi.NumOperands; i += 2)
			{
				let value = phi[i].Reg;
				let pred = mInfos[phi[i + 1].Block].mDef;
				if (pred.mValue.IsValid)
				{
					if (value == pred.mValue)
						continue;
					return false;
				}
				let incoming = mRegInfo.GetVirtualDef(value);
				if ((incoming == null) || !incoming.IsPHI || (incoming.mParent != pred.mBlock))
					return false;
				if (pred.mTag != null)
				{
					if (incoming == pred.mTag)
						continue;
					return false;
				}
				Tag(pred, incoming);
			}
		}
		return true;
	}
}
