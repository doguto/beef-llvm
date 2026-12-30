// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Utils/{PromoteMemoryToRegister,Mem2Reg}.cpp
using System;
using System.Collections;
using System.Diagnostics;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Support;

namespace BeefLLVM.Transforms.Utils;

/// Replaces allocas that are only loaded and stored by SSA values and phi nodes.
class PromoteMem2Reg
{
	/// The uses of one alloca.
	class AllocaInfo
	{
		public List<BasicBlock> mDefiningBlocks = new .() ~ delete _;
		public List<BasicBlock> mUsingBlocks = new .() ~ delete _;
		public MemoryInst mOnlyStore;
		public BasicBlock mOnlyBlock;
		public bool mUsedInOneBlock = true;
		/// Debug records about the alloca other than assign.
		public List<DbgRecord> mDbgUsers = new .() ~ delete _;
		/// Linked assign records, one for each part of a variable.
		public List<DbgRecord> mAssigns = new .() ~ delete _;

		public this(AllocaInst alloca)
		{
			for (let use in alloca.Uses)
			{
				let user = (Instruction)use.mUser;
				if (user.mOpcode == .Store)
				{
					mDefiningBlocks.Add(user.mParent);
					mOnlyStore = (MemoryInst)user;
				}
				else
					mUsingBlocks.Add(user.mParent);
				if (mOnlyBlock == null)
					mOnlyBlock = user.mParent;
				else if (mOnlyBlock != user.mParent)
					mUsedInOneBlock = false;
			}
			for (let record in DebugInfo.FindUsers(alloca, .. scope .()))
			{
				if (!record.IsAssign)
					mDbgUsers.Add(record);
			}
			let variables = scope HashSet<DebugVariable>();
			for (let record in DebugInfo.GetAssignMarkers(alloca, .. scope .()))
			{
				if (variables.Add(.(record, true)))
					mAssigns.Add(record);
			}
		}
	}

	struct State
	{
		public Value mValue;
		public MDNode mLocation;
	}

	DominatorTree mTree;
	AssumptionCache mAssumptions;
	List<AllocaInst> mAllocas = new .() ~ delete _;
	Dictionary<AllocaInst, int> mIndices = new .() ~ delete _;
	List<PHINode> mNewPhis = new .() ~ delete _;
	Dictionary<PHINode, int> mPhiToAlloca = new .() ~ delete _;
	/// By alloca index; null when promotion ended early.
	List<AllocaInfo> mInfos = new .() ~ DeleteContainerAndItems!(_);
	List<AllocaInfo> mFinished = new .() ~ DeleteContainerAndItems!(_);
	HashSet<DbgRecord> mAssignsToDelete = new .() ~ delete _;

	/// The values on the current path, and what to restore when leaving it.
	List<State> mStates = new .() ~ delete _;
	List<(int mIndex, State mState)> mUndo = new .() ~ delete _;
	List<(BasicBlock mBlock, BasicBlock mPred, int mUndoCount)> mWork = new .() ~ delete _;
	HashSet<BasicBlock> mVisited = new .() ~ delete _;
	bool mNoSignedZeros;

	this(Span<AllocaInst> allocas, DominatorTree tree, AssumptionCache assumptions)
	{
		mAllocas.AddRange(allocas);
		mTree = tree;
		mAssumptions = assumptions;
	}

	/// All allocas must be promotable and belong to the function of the tree. Without assumptions, facts attached to
	/// loads are dropped.
	public static void Promote(Span<AllocaInst> allocas, DominatorTree tree, AssumptionCache assumptions)
	{
		if (!allocas.IsEmpty)
			scope PromoteMem2Reg(allocas, tree, assumptions).Run();
	}

	static bool IsDroppable(Value value)
	{
		let call = value as CallBase;
		return (call != null) && call.IsDroppable;
	}

	static bool OnlyUsedByMarkers(Value value, bool allowDroppable)
	{
		for (let use in value.Uses)
		{
			let call = use.mUser as CallBase;
			if ((call == null) || (!call.IsLifetimeMarker && !(allowDroppable && call.IsDroppable)))
				return false;
		}
		return true;
	}

	public static bool IsPromotable(AllocaInst alloca)
	{
		for (let use in alloca.Uses)
		{
			let user = use.mUser as Instruction;
			if (user == null)
				return false;
			switch (user.mOpcode)
			{
			// Atomic accesses to a local variable are like any other.
			case .Load:
				if (user.IsVolatile || (user.mType != alloca.mAllocatedType))
					return false;
			case .Store:
				let value = user.GetOperand(0);
				if ((value == alloca) || (value.mType != alloca.mAllocatedType) || user.IsVolatile)
					return false;
			case .Call:
				let call = (CallBase)user;
				if (!call.IsLifetimeMarker && !call.IsDroppable && (call.IntrinsicBase != "llvm.fake.use"))
					return false;
			case .BitCast:
				if (!OnlyUsedByMarkers(user, true))
					return false;
			case .GetElementPtr:
				if (!((GetElementPtrInst)user).HasAllZeroIndices || !OnlyUsedByMarkers(user, true))
					return false;
			case .AddrSpaceCast:
				if (!OnlyUsedByMarkers(user, false))
					return false;
			default: return false;
			}
		}
		return true;
	}

	/// Everything but loads and stores of a promotable alloca can go.
	static void RemoveIntrinsicUsers(AllocaInst alloca)
	{
		for (let use in alloca.Uses)
		{
			let user = (Instruction)use.mUser;
			if ((user.mOpcode == .Load) || (user.mOpcode == .Store))
				continue;
			if (IsDroppable(user))
			{
				((CallBase)user).DropUse(use);
				continue;
			}
			if (!user.mType.IsVoid)
			{
				while (user.HasUses)
				{
					let inner = (Instruction)user.mUseList.mUser;
					if (IsDroppable(inner))
						((CallBase)inner).DropUse(user.mUseList);
					else
						inner.EraseFromParent();
				}
			}
			user.EraseFromParent();
		}
	}

	/// Keeps what the metadata of a load says about its value when the load goes away.
	void ConvertMetadata(MemoryInst load, Value value)
	{
		let context = load.Context;
		if ((value is UndefValue) && (load.GetMetadata((.)MDKind.NoUndef) != null))
		{
			// Undefined behavior; a store to poison marks the place without ending the block.
			let store = new MemoryInst(.Store, context.VoidType, context.GetBool(true), context.GetPoison(context.GetPointer())) { mAlign = 1 };
			store.InsertBefore(load);
			return;
		}
		if ((mAssumptions == null) || (load.GetMetadata((.)MDKind.NonNull) == null) || (load.GetMetadata((.)MDKind.NoUndef) == null))
			return;
		if (ValueTracking.IsKnownNonZero(value, SimplifyQuery(load.Module.mDataLayout, mTree, mAssumptions, load)))
			return;
		let isNonNull = new CmpInst(.INE, context.Int1Type, load, context.GetNull(load.mType));
		isNonNull.InsertAfter(load);
		let assume = Intrinsic.Get("llvm.assume").Declare(load.Module);
		let call = new CallBase(.Call, assume.mValueType, assume, scope Value[](isNonNull));
		call.InsertAfter(isNonNull);
		mAssumptions.Register(call);
	}

	void ReplaceLoad(MemoryInst load, Value value)
	{
		ConvertMetadata(load, value);
		// Only unreachable code loads what the load itself gives.
		load.ReplaceAllUsesWith((value == load) ? load.Context.GetPoison(load.mType) : value);
		load.EraseFromParent();
	}

	/// Describes the assignment that a store makes, before the store goes away.
	void UpdateDebugInfo(MemoryInst store, AllocaInfo info)
	{
		if (!info.mAssigns.IsEmpty)
		{
			let described = scope HashSet<DebugVariable>();
			for (let record in DebugInfo.GetAssignMarkers(store, .. scope .()))
			{
				described.Add(.(record, false));
				mAssignsToDelete.Add(record);
				let value = new DbgRecord("value", record.Location, record.Variable, record.Expression, record.DebugLoc);
				let inst = record.mInst;
				value.Track(inst);
				inst.mDbgRecords.Insert(inst.mDbgRecords.IndexOf(record), value);
			}
			for (let record in info.mAssigns)
			{
				if (!described.Contains(.(record, false)))
					DebugInfo.ConvertDeclare(record, store);
			}
		}
	}

	static void EraseUsers(AllocaInfo info)
	{
		for (let record in info.mDbgUsers)
		{
			if (record.IsDeclare || DIExpr.StartsWithDeref(record.Expression))
				record.EraseFromParent();
		}
	}

	/// Replaces the loads that a single store dominates. Returns whether that was all.
	bool RewriteSingleStore(AllocaInst alloca, AllocaInfo info)
	{
		let store = info.mOnlyStore;
		var value = store.GetOperand(0);
		// Uninitialized memory may take any value, but not poison.
		let mustDominate = (value is Instruction) || !ValueTracking.IsGuaranteedNotToBePoison(value);
		info.mUsingBlocks.Clear();
		for (let use in alloca.Uses)
		{
			let load = (MemoryInst)use.mUser;
			if (load == store)
				continue;
			if (mustDominate && ((load.mParent == store.mParent) ? load.ComesBefore(store) : !mTree.Dominates(store.mParent, load.mParent)))
			{
				info.mUsingBlocks.Add(load.mParent);
				continue;
			}
			if (value == load)
				value = alloca.Context.GetPoison(load.mType);
			ReplaceLoad(load, value);
		}
		if (!info.mUsingBlocks.IsEmpty)
			return false;

		UpdateDebugInfo(store, info);
		for (let record in info.mDbgUsers)
		{
			if (record.IsDeclare)
				DebugInfo.ConvertDeclare(record, store);
			else if (!DIExpr.StartsWithDeref(record.Expression))
				continue;
			else if (record.IsValue)
				DebugInfo.InsertValueAtStore(record, store);
			record.EraseFromParent();
		}
		DebugInfo.DeleteAssignMarkers(alloca);
		store.EraseFromParent();
		alloca.EraseFromParent();
		return true;
	}

	/// Replaces each load by the store in front of it. Fails when a load comes before every store, as loops may then
	/// carry a value from one iteration to the next.
	bool PromoteSingleBlock(AllocaInst alloca, AllocaInfo info)
	{
		let stores = scope List<MemoryInst>();
		for (let use in alloca.Uses)
		{
			let user = (Instruction)use.mUser;
			if (user.mOpcode == .Store)
				stores.Add((MemoryInst)user);
		}
		if (!info.mOnlyBlock.mOrderValid)
			info.mOnlyBlock.RenumberInstructions();
		stores.Sort(scope (a, b) => a.mOrder <=> b.mOrder);
		for (let use in alloca.Uses)
		{
			let load = use.mUser as MemoryInst;
			if (load.mOpcode != .Load)
				continue;
			// Removing instructions keeps the numbers in order, and new ones are never among the stores.
			int low = 0, high = stores.Count;
			while (low < high)
			{
				let middle = (low + high) / 2;
				if (stores[middle].mOrder < load.mOrder)
					low = middle + 1;
				else
					high = middle;
			}
			if ((low == 0) && !stores.IsEmpty)
				return false;
			ReplaceLoad(load, (low == 0) ? alloca.Context.GetUndef(load.mType) : stores[low - 1].GetOperand(0));
		}
		while (alloca.HasUses)
		{
			let store = (MemoryInst)alloca.mUseList.mUser;
			UpdateDebugInfo(store, info);
			for (let record in info.mDbgUsers)
			{
				if (record.IsDeclare)
					DebugInfo.ConvertDeclare(record, store);
			}
			store.EraseFromParent();
		}
		DebugInfo.DeleteAssignMarkers(alloca);
		EraseUsers(info);
		alloca.EraseFromParent();
		return true;
	}

	/// The blocks at whose start the variable holds a value that is loaded later.
	void ComputeLiveIn(AllocaInst alloca, AllocaInfo info, HashSet<BasicBlock> defBlocks, HashSet<BasicBlock> liveIn)
	{
		let work = scope List<BasicBlock>(info.mUsingBlocks.GetEnumerator());
		for (int i = 0; i < work.Count; i++)
		{
			if (!defBlocks.Contains(work[i]))
				continue;
			for (let inst in work[i].Instructions)
			{
				if ((inst.mOpcode == .Load) && (inst.GetOperand(0) == alloca))
					break;
				if ((inst.mOpcode == .Store) && (inst.GetOperand(1) == alloca))
				{
					work.RemoveAtFast(i--);
					break;
				}
			}
		}
		let preds = scope List<BasicBlock>();
		while (!work.IsEmpty)
		{
			let block = work.PopBack();
			if (!liveIn.Add(block))
				continue;
			preds.Clear();
			block.GetPredecessors(preds);
			for (let pred in preds)
			{
				if (!defBlocks.Contains(pred))
					work.Add(pred);
			}
		}
	}

	void InsertPhis(AllocaInst alloca, int index, AllocaInfo info)
	{
		let defBlocks = scope HashSet<BasicBlock>();
		for (let block in info.mDefiningBlocks)
			defBlocks.Add(block);
		let liveIn = scope HashSet<BasicBlock>();
		ComputeLiveIn(alloca, info, defBlocks, liveIn);
		let blocks = scope List<BasicBlock>();
		IteratedDominanceFrontier.Calculate<BasicBlock>(mTree, defBlocks, liveIn, blocks);
		blocks.Sort(scope (a, b) => a.mNumber <=> b.mNumber);
		for (let block in blocks)
		{
			let phi = new PHINode(alloca.mAllocatedType, block.GetPredecessors(.. scope .()).Count);
			block.Insert(phi, block.mFirst);
			block.mFunc.mSymbols.SetName(phi, scope $"{alloca.Name}.{@block.Index}");
			mNewPhis.Add(phi);
			mPhiToAlloca[phi] = index;
		}
	}

	void Run()
	{
		let func = mTree.mRootNode.mBlock.mFunc;
		let context = func.Context;
		let noSignedZeros = func.mAttributes.mFn?.Get("no-signed-zeros-fp-math");
		mNoSignedZeros = (noSignedZeros != null) && (noSignedZeros.mString == "true");

		for (int i = 0; i < mAllocas.Count; i++)
		{
			let alloca = mAllocas[i];
			RemoveIntrinsicUsers(alloca);
			AllocaInfo info = null;
			bool done = !alloca.HasUses;
			if (done)
				alloca.EraseFromParent();
			else
			{
				info = new AllocaInfo(alloca);
				done = ((info.mDefiningBlocks.Count == 1) && RewriteSingleStore(alloca, info)) ||
					(info.mUsedInOneBlock && PromoteSingleBlock(alloca, info));
			}
			if (done)
			{
				delete info;
				mAllocas.RemoveAtFast(i--);
				continue;
			}
			mInfos.Add(info);
			mIndices[alloca] = i;
			InsertPhis(alloca, i, info);
		}
		if (mAllocas.IsEmpty)
		{
			CleanUpAssigns();
			return;
		}

		for (let alloca in mAllocas)
			mStates.Add(.() { mValue = context.GetUndef(alloca.mAllocatedType) });
		mWork.Add((func.mFirst, null, 0));
		while (!mWork.IsEmpty)
		{
			let (block, pred, undoCount) = mWork.PopBack();
			while (mUndo.Count > undoCount)
			{
				let (index, state) = mUndo.PopBack();
				mStates[index] = state;
			}
			Rename(block, pred);
		}

		for (let alloca in mAllocas)
		{
			DebugInfo.DeleteAssignMarkers(alloca);
			// Uses that are left are in unreachable blocks.
			if (alloca.HasUses)
				alloca.ReplaceAllUsesWith(context.GetPoison(alloca.mType));
			alloca.EraseFromParent();
		}
		for (let info in mInfos)
			EraseUsers(info);
		SimplifyPhis();
		CompletePhis();
		CleanUpAssigns();
	}

	void CleanUpAssigns()
	{
		for (let record in mAssignsToDelete)
			record.EraseFromParent();
	}

	/// Phi nodes that merge one value become that value, which can make others trivial.
	void SimplifyPhis()
	{
		let query = SimplifyQuery(mTree.mRootNode.mBlock.mFunc.mModule.mDataLayout, mTree, mAssumptions);
		bool changed = true;
		while (changed)
		{
			changed = false;
			int kept = 0;
			for (let phi in mNewPhis)
			{
				if (let value = InstructionSimplify.Simplify(phi, query))
				{
					phi.ReplaceAllUsesWith(value);
					phi.EraseFromParent();
					changed = true;
				}
				else
					mNewPhis[kept++] = phi;
			}
			mNewPhis.Resize(kept);
		}
	}

	/// Adds poison for edges from unreachable blocks, which renaming never visits.
	void CompletePhis()
	{
		let preds = scope List<BasicBlock>();
		for (let first in mNewPhis)
		{
			let block = first.mParent;
			if (block.mFirst != first)
				continue;
			preds.Clear();
			block.GetPredecessors(preds);
			let known = first.NumIncoming;
			if (known == preds.Count)
				continue;
			preds.Sort(scope (a, b) => a.mNumber <=> b.mNumber);
			for (int i < known)
				preds.Remove(first.GetIncomingBlock(i));
			for (var phi = first; (phi != null) && (phi.NumIncoming == known); phi = phi.mNext as PHINode)
			{
				for (let pred in preds)
					phi.AddIncoming(phi.Context.GetPoison(phi.mType), pred);
			}
		}
	}

	void SetState(int index, Value value, MDNode location)
	{
		mUndo.Add((index, mStates[index]));
		mStates[index] = .() { mValue = value, mLocation = location };
	}

	/// Replaces the accesses in a block, given the values at the end of pred, and goes on to the successors.
	void Rename(BasicBlock block, BasicBlock pred)
	{
		if (var phi = block.mFirst as PHINode)
		{
			if (mPhiToAlloca.ContainsKey(phi))
			{
				int edges = 0;
				for (let successor in pred.GetSuccessors(.. scope .()))
					edges += (successor == block) ? 1 : 0;
				// Phi nodes that were here before have more entries.
				let known = phi.NumIncoming;
				repeat
				{
					let index = mPhiToAlloca[phi];
					let state = mStates[index];
					phi.DebugLoc = (known > 0) ? DebugInfo.GetMergedLocation(phi.DebugLoc, state.mLocation) : state.mLocation;
					for (int i < edges)
						phi.AddIncoming(state.mValue, pred);
					if (mNoSignedZeros && phi.IsFPMathOperator)
						phi.mFlags |= .NoSignedZeros;
					SetState(index, phi, state.mLocation);
					for (let record in mInfos[index].mAssigns)
						DebugInfo.ConvertDeclare(record, phi);
					for (let record in mInfos[index].mDbgUsers)
					{
						if (record.IsDeclare)
							DebugInfo.ConvertDeclare(record, phi);
					}
					phi = phi.mNext as PHINode;
				}
				while ((phi != null) && (phi.NumIncoming == known));
			}
		}
		if (!mVisited.Add(block))
			return;

		for (let inst in block.Instructions)
		{
			if ((inst.mOpcode != .Load) && (inst.mOpcode != .Store))
				continue;
			let access = (MemoryInst)inst;
			let alloca = access.Pointer as AllocaInst;
			if (alloca == null)
				continue;
			if (!mIndices.TryGetValue(alloca, let index))
				continue;
			if (inst.mOpcode == .Load)
			{
				ReplaceLoad(access, mStates[index].mValue);
				continue;
			}
			SetState(index, inst.GetOperand(0), inst.DebugLoc);
			UpdateDebugInfo(access, mInfos[index]);
			for (let record in mInfos[index].mDbgUsers)
			{
				if (record.IsDeclare)
					DebugInfo.ConvertDeclare(record, access);
			}
			access.EraseFromParent();
		}

		let successors = block.GetSuccessors(.. scope .());
		let seen = scope HashSet<BasicBlock>();
		for (int i = successors.Count - 1; i >= 0; i--)
		{
			if (seen.Add(successors[i]))
				mWork.Add((successors[i], block, mUndo.Count));
		}
	}
}

/// mem2reg
class PromotePass : FunctionPass
{
	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		let tree = analyses.Get<DominatorTree>(func);
		let assumptions = analyses.Get<AssumptionCache>(func);
		bool changed = false;
		let allocas = scope List<AllocaInst>();
		while (true)
		{
			// Promoting one alloca may make others promotable that held its address.
			allocas.Clear();
			for (let inst in func.mFirst.Instructions)
			{
				if (let alloca = inst as AllocaInst)
				{
					if (PromoteMem2Reg.IsPromotable(alloca))
						allocas.Add(alloca);
				}
			}
			if (allocas.IsEmpty)
				return changed ? .CFG() : .All();
			PromoteMem2Reg.Promote(allocas, tree, assumptions);
			changed = true;
		}
	}
}
