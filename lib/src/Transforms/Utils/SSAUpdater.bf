// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Utils/SSAUpdater.cpp and llvm/include/llvm/Transforms/Utils/SSAUpdaterImpl.h
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;

namespace BeefLLVM.Transforms.Utils;

/// Rewrites a variable with several definitions into SSA form, with phi nodes where definitions meet.
class SSAUpdater
{
	class BlockInfo
	{
		public BasicBlock mBlock;
		/// The value at the end of the block, once known.
		public Value mValue;
		/// The block whose value reaches the end of this one.
		public BlockInfo mDef;
		/// Position in postorder. During the walk 0 means not reached, -1 queued and -2 on the current path.
		public int mNumber;
		public BlockInfo mIDom;
		public List<BlockInfo> mPreds = new .() ~ delete _;
		/// The existing phi node that would stand for the value here, while it is being checked.
		public PHINode mTag;

		public this(BasicBlock block, Value value)
		{
			mBlock = block;
			mValue = value;
			if (value != null)
				mDef = this;
		}
	}

	/// Values at the ends of blocks.
	Dictionary<BasicBlock, Value> mAvailable = new .() ~ delete _;
	IRType mType;
	String mName = new .() ~ delete _;
	/// Phi nodes created are appended when this is set.
	public List<PHINode> mInsertedPhis;

	// State of one query.
	Dictionary<BasicBlock, BlockInfo> mInfos = new .() ~ delete _;
	List<BlockInfo> mOwned = new .() ~ DeleteContainerAndItems!(_);

	public this(List<PHINode> insertedPhis = null)
	{
		mInsertedPhis = insertedPhis;
	}

	/// Starts over with a new variable. The name is given to new phi nodes.
	public void Initialize(IRType type, StringView name)
	{
		mAvailable.Clear();
		mType = type;
		mName.Set(name);
	}

	public void AddAvailableValue(BasicBlock block, Value value) => mAvailable[block] = value;

	/// Null when the value has not been computed.
	public Value FindValue(BasicBlock block) => mAvailable.TryGetValue(block, let value) ? value : null;

	/// In front of a phi node the predecessors are listed in its order, which saves a walk over uses.
	static void FindPredecessors(BasicBlock block, List<BasicBlock> preds)
	{
		if (let phi = block.mFirst as PHINode)
		{
			for (int i < phi.NumIncoming)
				preds.Add(phi.GetIncomingBlock(i));
		}
		else
			block.GetPredecessors(preds);
	}

	PHINode CreatePhi(BasicBlock block)
	{
		let phi = new PHINode(mType, FindPredecessors(block, .. scope .()).Count);
		block.Insert(phi, block.mFirst);
		block.mFunc.mSymbols.SetName(phi, mName);
		return phi;
	}

	/// The value where the block starts, for uses in front of a definition in the same block.
	public Value GetValueInMiddleOfBlock(BasicBlock block)
	{
		if (FindValue(block) == null)
			return GetValueAtEndOfBlock(block);
		let preds = FindPredecessors(block, .. scope .());
		if (preds.IsEmpty)
			return block.Context.GetPoison(mType);
		let values = scope List<Value>();
		bool singular = true;
		for (let pred in preds)
		{
			values.Add(GetValueAtEndOfBlock(pred));
			singular &= values.Back == values[0];
		}
		if (singular)
			return values[0];
		if (block.mFirst.mOpcode == .PHI)
		{
			let wanted = scope Dictionary<BasicBlock, Value>();
			for (let pred in preds)
				wanted[pred] = values[@pred.Index];
			for (var inst = block.mFirst; inst.mOpcode == .PHI; inst = inst.mNext)
			{
				let phi = (PHINode)inst;
				bool equal = phi.NumIncoming == wanted.Count;
				for (int i = 0; equal && (i < phi.NumIncoming); i++)
					equal = wanted[phi.GetIncomingBlock(i)] == phi.GetIncomingValue(i);
				if (equal)
					return phi;
			}
		}
		let phi = CreatePhi(block);
		for (let pred in preds)
			phi.AddIncoming(values[@pred.Index], pred);
		let simple = InstructionSimplify.Simplify(phi, SimplifyQuery(block.mFunc.mModule.mDataLayout));
		if (simple != null)
		{
			phi.EraseFromParent();
			return simple;
		}
		phi.DebugLoc = block.FirstNonPhi?.DebugLoc;
		mInsertedPhis?.Add(phi);
		return phi;
	}

	/// Points a use at the value that reaches it. Uses behind a definition in their block must be handled by the caller.
	public void RewriteUse(Use* use)
	{
		let user = (Instruction)use.mUser;
		if (let phi = user as PHINode)
			use.Set(GetValueAtEndOfBlock(phi.GetIncomingBlock(use.OperandIndex / 2)));
		else
			use.Set(GetValueInMiddleOfBlock(user.mParent));
	}

	/// Attaches copies of the debug records about phi nodes in a block to the new phi nodes that use these.
	/// (insertDebugValuesForPHIs in Local.cpp)
	public static void InsertDebugValuesForPhis(BasicBlock block, List<PHINode> inserted)
	{
		let records = scope Dictionary<PHINode, DbgRecord>();
		for (let inst in block.Instructions)
		{
			if (inst.mDbgRecords == null)
				continue;
			for (let record in inst.mDbgRecords)
			{
				if (record.IsLabel)
					continue;
				for (let value in record.GetLocationValues(.. scope .()))
				{
					if (let phi = value as PHINode)
						records.TryAdd(phi, record);
				}
			}
		}
		if (records.IsEmpty)
			return;
		let copies = scope List<(BasicBlock block, DbgRecord old, DbgRecord copy)>();
		for (let phi in inserted)
		{
			let parent = phi.mParent;
			if (parent.FirstNonPhi.IsEHPad)
				continue;
			for (int i < phi.NumIncoming)
			{
				let value = phi.GetIncomingValue(i) as PHINode;
				if (value == null)
					continue;
				if (!records.TryGetValue(value, let record))
					continue;
				DbgRecord copy = null;
				for (let entry in copies)
				{
					if ((entry.block == parent) && (entry.old == record))
						copy = entry.copy;
				}
				if (copy == null)
				{
					copy = record.Clone();
					copies.Add((parent, record, copy));
					parent.FirstInsertionPoint.AddDbgRecord(copy, true);
				}
				if (copy.GetLocationValues(.. scope .()).Contains(value))
					copy.ReplaceLocationValue(value, phi);
			}
		}
	}

	/// Points debug records about inst in other blocks at the value that reaches them.
	public void UpdateDebugValues(Instruction inst)
	{
		for (let record in DebugInfo.FindUsers(inst, .. scope .()))
		{
			if (record.IsValue && (record.mInst.mParent != inst.mParent))
				UpdateDebugValue(inst, record);
		}
	}

	public void UpdateDebugValue(Instruction inst, DbgRecord record)
	{
		let block = record.mInst.mParent;
		if (FindValue(block) != null)
			record.ReplaceLocationValue(inst, GetValueAtEndOfBlock(block));
		else
			record.KillLocation();
	}

	/// The value at the end of the block, creating phi nodes on the way as needed.
	public Value GetValueAtEndOfBlock(BasicBlock block)
	{
		let known = FindValue(block);
		if (known != null)
			return known;
		mInfos.Clear();
		ClearAndDeleteItems!(mOwned);
		let blocks = scope List<BlockInfo>();
		let entry = BuildBlockList(block, blocks);
		if (blocks.IsEmpty)
		{
			// Nothing defined reaches the block.
			let poison = block.Context.GetPoison(mType);
			mAvailable[block] = poison;
			return poison;
		}
		FindDominators(blocks, entry);
		FindPhiPlacement(blocks);
		FindAvailableValues(blocks);
		return mInfos[block].mDef.mValue;
	}

	BlockInfo CreateInfo(BasicBlock block, Value value)
	{
		let info = new BlockInfo(block, value);
		mOwned.Add(info);
		if (block != null)
			mInfos[block] = info;
		return info;
	}

	/// Collects the blocks between block and the definitions that reach it, in postorder from the definitions. Returns
	/// an artificial entry in front of all definitions.
	BlockInfo BuildBlockList(BasicBlock block, List<BlockInfo> blocks)
	{
		let roots = scope List<BlockInfo>();
		let work = scope List<BlockInfo>();
		work.Add(CreateInfo(block, null));
		let neighbours = scope List<BasicBlock>();
		while (!work.IsEmpty)
		{
			let info = work.PopBack();
			neighbours.Clear();
			FindPredecessors(info.mBlock, neighbours);
			for (let pred in neighbours)
			{
				if (mInfos.TryGetValue(pred, let seen))
				{
					info.mPreds.Add(seen);
					continue;
				}
				let predInfo = CreateInfo(pred, FindValue(pred));
				info.mPreds.Add(predInfo);
				((predInfo.mValue != null) ? roots : work).Add(predInfo);
			}
		}

		let entry = CreateInfo(null, null);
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
				if (info.mValue == null)
					blocks.Add(info);
				work.PopBack();
				continue;
			}
			info.mNumber = -2;
			neighbours.Clear();
			info.mBlock.GetSuccessors(neighbours);
			for (let successor in neighbours)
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
						pred.mValue = pred.mBlock.Context.GetPoison(mType);
						mAvailable[pred.mBlock] = pred.mValue;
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

	void FindPhiPlacement(List<BlockInfo> blocks)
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
		if (singular == null)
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
			FindExistingPhi(info.mBlock);
			if (info.mValue != null)
				continue;
			info.mValue = CreatePhi(info.mBlock);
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
			let phi = info.mValue as PHINode;
			if ((phi == null) || (phi.NumIncoming != 0))
				continue;
			for (let pred in info.mPreds)
				phi.AddIncoming(pred.mDef.mValue, pred.mBlock);
			mInsertedPhis?.Add(phi);
		}
	}

	void FindExistingPhi(BasicBlock block)
	{
		let tagged = scope List<BlockInfo>();
		for (var inst = block.mFirst; inst.mOpcode == .PHI; inst = inst.mNext)
		{
			let matches = MatchesPhi((PHINode)inst, tagged);
			for (let info in tagged)
			{
				if (matches)
				{
					info.mValue = info.mTag;
					mAvailable[info.mBlock] = info.mTag;
				}
				info.mTag = null;
			}
			if (matches)
				break;
			tagged.Clear();
		}
	}

	/// Whether the phi node, together with others it refers to, is what would be created.
	bool MatchesPhi(PHINode start, List<BlockInfo> tagged)
	{
		let work = scope List<PHINode>();
		void Tag(BlockInfo info, PHINode phi)
		{
			info.mTag = phi;
			tagged.Add(info);
			work.Add(phi);
		}
		Tag(mInfos[start.mParent], start);
		while (!work.IsEmpty)
		{
			let phi = work.PopBack();
			for (int i < phi.NumIncoming)
			{
				let value = phi.GetIncomingValue(i);
				let pred = mInfos[phi.GetIncomingBlock(i)].mDef;
				if (pred.mValue != null)
				{
					if (value == pred.mValue)
						continue;
					return false;
				}
				let incoming = value as PHINode;
				if ((incoming == null) || (incoming.mParent != pred.mBlock))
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

/// Replaces the loads of one location by the values stored there. Subclasses decide what happens to the stores.
class LoadAndStorePromoter
{
	protected SSAUpdater mUpdater;

	/// The first of the accesses must be a load or store.
	public this(Span<Instruction> accesses, SSAUpdater updater, StringView name = "")
	{
		mUpdater = updater;
		if (accesses.IsEmpty)
			return;
		let value = (accesses[0].mOpcode == .Store) ? accesses[0].GetOperand(0) : accesses[0];
		updater.Initialize(value.mType, name.IsEmpty ? value.Name : name);
	}

	protected virtual void DoExtraRewritesBeforeFinalDeletion() { }
	/// Called before the uses of a load change.
	protected virtual void ReplaceLoadWithValue(MemoryInst load, Value value) { }
	/// Called before an access is erased.
	protected virtual void InstructionDeleted(Instruction inst) { }
	protected virtual void UpdateDebugInfo(Instruction store) { }
	protected virtual bool ShouldDelete(Instruction inst) => true;
	/// The contents of an alloca among the accesses.
	protected virtual Value GetValueForAlloca(AllocaInst alloca) => null;

	public void Run(Span<Instruction> accesses)
	{
		let byBlock = scope Dictionary<BasicBlock, List<Instruction>>();
		defer { for (let list in byBlock.Values) delete list; }
		for (let inst in accesses)
		{
			if (byBlock.TryAdd(inst.mParent, let _, let list))
				*list = new .();
			(*list).Add(inst);
		}

		let liveIn = scope List<MemoryInst>();
		let replaced = scope Dictionary<Value, Value>();
		for (let access in accesses)
		{
			let block = access.mParent;
			let uses = byBlock[block];
			if (uses.IsEmpty)
				continue;
			bool hasStore = false;
			for (let inst in uses)
				hasStore |= inst.mOpcode != .Load;
			if (hasStore && (uses.Count > 1))
				uses.Sort(scope (a, b) => (a == b) ? 0 : a.ComesBefore(b) ? -1 : 1);
			Value stored = null;
			for (let inst in uses)
			{
				switch (inst.mOpcode)
				{
				case .Load:
					if (stored != null)
					{
						ReplaceLoadWithValue((.)inst, stored);
						inst.ReplaceAllUsesWith(stored);
						replaced[inst] = stored;
					}
					else
						liveIn.Add((.)inst);
				case .Store:
					UpdateDebugInfo(inst);
					stored = inst.GetOperand(0);
				default:
					stored = GetValueForAlloca((.)inst);
				}
			}
			if (stored != null)
				mUpdater.AddAvailableValue(block, stored);
			uses.Clear();
		}

		for (let load in liveIn)
		{
			var value = mUpdater.GetValueInMiddleOfBlock(load.mParent);
			ReplaceLoadWithValue(load, value);
			// Only unreachable code loads what the load itself gives.
			if (value == load)
				value = load.Context.GetPoison(load.mType);
			load.ReplaceAllUsesWith(value);
			replaced[load] = value;
		}

		DoExtraRewritesBeforeFinalDeletion();
		for (let inst in accesses)
		{
			if (!ShouldDelete(inst))
				continue;
			if (inst.HasUses)
			{
				// Phi nodes may have picked up a load that was replaced later.
				var value = replaced[inst];
				while (replaced.TryGetValue(value, let next))
					value = next;
				ReplaceLoadWithValue((.)inst, value);
				inst.ReplaceAllUsesWith(value);
			}
			InstructionDeleted(inst);
			inst.EraseFromParent();
		}
	}
}
