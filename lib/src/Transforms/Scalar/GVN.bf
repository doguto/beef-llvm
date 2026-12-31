// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Scalar/GVN.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;
using static BeefLLVM.IR.PatternMatch;

namespace BeefLLVM.Transforms.Scalar;

struct GVNOptions
{
	/// Partial redundancy elimination: an instruction that is redundant on all ways but one is put on that one.
	public bool mPRE = true;
	public bool mLoadPRE = true;
	public bool mLoadInLoopPRE = true;
	public bool mSplitBackedge = false;
	public bool mMemDep = true;
	public bool mMemorySSA = false;

	public this() { }

	/// Parses the part of the pass name between the angle brackets.
	public static bool Parse(StringView text, out Self options)
	{
		options = .();
		for (var name in text.Split(';', .RemoveEmptyEntries))
		{
			let enable = !name.StartsWith("no-");
			if (!enable)
				name.RemoveFromStart(3);
			switch (name)
			{
			case "pre": options.mPRE = enable;
			case "load-pre": options.mLoadPRE = enable;
			case "split-backedge-load-pre": options.mSplitBackedge = enable;
			// Only one of these two is used.
			case "memdep":
				options.mMemDep = enable;
				options.mMemorySSA = !enable;
			case "memoryssa":
				options.mMemorySSA = enable;
				options.mMemDep = !enable;
			default: return false;
			}
		}
		return true;
	}
}

/// Global value numbering: values with the same number as one that dominates them are replaced by it. Also replaces loads
/// by what was stored or loaded before, and uses what branches say about values.
class GVNPass : FunctionPass
{
	/// Where the value of a load can come from.
	struct AvailableValue
	{
		public enum Kind
		{
			/// A value, from mOffset bytes on.
			case Simple;
			/// The same for another load, which may lose metadata.
			case Load;
			/// A memset or memcpy.
			case MemIntrinsic;
			/// The block is dead.
			case Undef;
			/// A select of addresses, at both of which values are known.
			case Select;
		}

		public Kind mKind;
		public Value mValue;
		public int mOffset;
		public Value mIfTrue, mIfFalse;

		public this(Kind kind, Value value = null, int offset = 0, Value ifTrue = null, Value ifFalse = null)
		{
			mKind = kind;
			mValue = value;
			mOffset = offset;
			mIfTrue = ifTrue;
			mIfFalse = ifFalse;
		}

		/// The value as the type of the load. New instructions go in front of before.
		public Value Materialize(MemoryInst load, Instruction before)
		{
			let func = load.Func;
			switch (mKind)
			{
			case .Simple: return (mValue.mType == load.mType) ? mValue : VNCoercion.GetValue(mValue, mOffset, load.mType, before, func);
			case .Load:
				let source = (MemoryInst)mValue;
				if ((source.mType == load.mType) && (mOffset == 0))
				{
					Local.CombineMetadataForCSE(source, load, false);
					return source;
				}
				let result = VNCoercion.GetValue(source, mOffset, load.mType, before, func);
				// The load has more users now, for which its metadata may not hold. If it is undefined behavior to break
				// it, that does not matter.
				if (source.GetMetadata((.)MDKind.NoUndef) == null)
					source.DropMetadataExcept(.Dereferenceable, .DereferenceableOrNull, .InvariantLoad, .InvariantGroup);
				return result;
			case .MemIntrinsic: return VNCoercion.GetMemIntrinsicValue((.)mValue, mOffset, load.mType, before, func.mModule.mDataLayout);
			case .Select:
				let select = (Instruction)mValue;
				let result = new Instruction(.Select, mIfTrue.mType, select.GetOperand(0), mIfTrue, mIfFalse);
				result.InsertBefore(select);
				result.DebugLoc = load.DebugLoc;
				return result;
			case .Undef: Runtime.FatalError("GVN: value from a dead block");
			}
		}
	}

	struct AvailableInBlock
	{
		public BasicBlock mBlock;
		public AvailableValue mValue;

		public this(BasicBlock block, AvailableValue value)
		{
			mBlock = block;
			mValue = value;
		}

		public Value Materialize(MemoryInst load) => mValue.Materialize(load, mBlock.Terminator);
	}

	enum Availability { Unavailable, Available, Speculative }

	/// Where an equality holds: on an edge and all that it dominates, or behind an instruction.
	struct Scope
	{
		public BasicBlockEdge? mEdge;
		public Instruction mInst;

		public this(BasicBlockEdge edge)
		{
			mEdge = edge;
			mInst = null;
		}

		public this(Instruction inst)
		{
			mEdge = null;
			mInst = inst;
		}

		public bool Dominates(DominatorTree tree, Use* use) => mEdge.HasValue ? tree.Dominates(mEdge.Value, use) : tree.Dominates(mInst, use);
	}

	const int cMaxDependences = 100;
	const int cMaxSpeculations = 600;
	/// For values behind a select of addresses.
	const int cMaxVisitedInsts = 100;
	/// For a load to hoist.
	const int cMaxInstsPerBlock = 100;

	readonly GVNOptions mOptions;
	TargetLibraryInfo mLibrary;
	AAResults mAA;
	AssumptionCache mAssumptions;
	DominatorTree mTree;
	LoopInfo mLoops;
	/// Null if turned off.
	MemoryDependence mDependence;
	/// Null if there is no MemorySSA to keep up to date.
	MemorySSAUpdater mUpdater;
	ImplicitControlFlowTracking mControlFlow;
	GVNLeaders mLeaders;
	GVNValueTable mNumbers;
	/// Blocks that cannot be reached, but whose edges still exist.
	SetVector<BasicBlock> mDeadBlocks;
	/// Positions in reverse post order. Empty when they have to be computed again.
	Dictionary<BasicBlock, int> mOrder;
	/// Critical edges in the way of moving instructions, split when it is safe to do.
	List<(Instruction terminator, int index)> mToSplit;

	public this(GVNOptions options)
	{
		mOptions = options;
	}

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		mAssumptions = analyses.Get<AssumptionCache>(func);
		mTree = analyses.Get<DominatorTree>(func);
		mLibrary = analyses.Get<TargetLibraryInfo>(func);
		mAA = analyses.Get<AAResults>(func);
		mDependence = mOptions.mMemDep ? analyses.Get<MemoryDependence>(func) : null;
		mLoops = analyses.Get<LoopInfo>(func);
		let memory = mOptions.mMemorySSA ? analyses.Get<MemorySSA>(func) : analyses.GetCached<MemorySSA>(func);
		mUpdater = null;
		if (memory != null)
			mUpdater = scope:: .(memory);
		mControlFlow = scope .();
		mLeaders = scope .();
		mNumbers = scope .(mAA, mTree, mDependence, mLeaders);
		mDeadBlocks = scope .();
		mOrder = scope .();
		mToSplit = scope .();

		bool changed = false;
		let treeUpdater = scope:: DomTreeUpdater(mTree);
		for (var block = func.mFirst; block != null; )
		{
			let next = block.mNext;
			changed |= BasicBlockUtils.MergeBlockIntoPredecessor(block, null, mLoops, mUpdater, treeUpdater);
			block = next;
		}
		treeUpdater.Flush();
		if (changed)
			mDependence?.InvalidatePredecessors();
		while (Iterate(func))
			changed = true;
		if (mOptions.mPRE)
		{
			// Instructions in dead blocks were not looked at, but may be operands of phi nodes.
			for (let block in mDeadBlocks)
			{
				for (let inst in block.Instructions)
					mLeaders.Insert(mNumbers.GetOrAdd(inst), inst, block);
			}
			while (PerformPRE(func))
				changed = true;
		}
		if (!changed)
			return PreservedAnalyses.All();
		let preserved = PreservedAnalyses.None().Preserve<DominatorTree>().Preserve<TargetLibraryInfo>().Preserve<LoopInfo>();
		return (memory != null) ? preserved.Preserve<MemorySSA>() : preserved;
	}

	bool Iterate(IRFunction func)
	{
		mNumbers.Clear();
		mLeaders.Clear();
		mControlFlow.Clear();
		mOrder.Clear();
		bool changed = false;
		for (let block in GraphUtils.GetReversePostOrder(func.mFirst, .. scope .()))
			changed |= ProcessBlock(block);
		return changed;
	}

	bool ProcessBlock(BasicBlock block)
	{
		if (mDeadBlocks.Contains(block))
			return false;
		let duplicates = scope HashSet<PHINode>();
		bool changed = Local.EliminateDuplicatePHINodes(block, duplicates);
		for (let phi in duplicates)
			Remove(phi);
		for (var inst = block.mFirst; inst != null; )
		{
			let next = inst.mNext;
			changed |= ProcessInstruction(inst);
			inst = next;
		}
		return changed;
	}

	// Bookkeeping

	void Remove(Instruction inst)
	{
		mNumbers.Erase(inst);
		mDependence?.RemoveInstruction(inst);
		mUpdater?.Remove(inst);
		mControlFlow.OnRemove(inst);
		inst.EraseFromParent();
	}

	void SalvageAndRemove(Instruction inst)
	{
		Local.SalvageDebugInfo(inst);
		Remove(inst);
	}

	/// More is known about a pointer now, as it got the uses of another one.
	void InvalidatePointer(Value value)
	{
		if ((mDependence != null) && value.mType.IsPtrOrPtrVector)
			mDependence.InvalidatePointer(value);
	}

	/// A value with the number that is available at the end of a block, preferably a constant.
	Value FindLeader(BasicBlock block, uint32 number)
	{
		Value result = null;
		for (let leader in mLeaders.Get(number))
		{
			if (!mTree.Dominates(leader.block, block))
				continue;
			result = leader.value;
			if (result is Constant)
				break;
		}
		return result;
	}

	CriticalEdgeOptions SplitOptions => .(mTree, mLoops, mUpdater);

	BasicBlock SplitCriticalEdge(BasicBlock pred, BasicBlock succ)
	{
		var options = SplitOptions;
		options.mPreserveLoopSimplify = false;
		let block = CriticalEdges.Split(pred, succ, options);
		if (block != null)
			OnSplit();
		return block;
	}

	void OnSplit()
	{
		mDependence?.InvalidatePredecessors();
		mOrder.Clear();
	}

	// Instructions

	bool ProcessInstruction(Instruction inst)
	{
		if (let value = InstructionSimplify.Simplify(inst, .(inst.Module.mDataLayout, mLibrary, mTree, mAssumptions)))
		{
			bool changed = false;
			if (inst.HasUses)
			{
				mControlFlow.OnReplace(inst);
				inst.ReplaceAllUsesWith(value);
				changed = true;
			}
			if (Local.IsTriviallyDead(inst, mLibrary))
			{
				SalvageAndRemove(inst);
				changed = true;
			}
			if (changed)
			{
				InvalidatePointer(value);
				return true;
			}
		}

		switch (inst.mOpcode)
		{
		case .Load:
			if (ProcessLoad((.)inst))
				return true;
			mLeaders.Insert(mNumbers.GetOrAdd(inst), inst, inst.mParent);
			return false;
		case .Br:
			if (inst.NumOperands != 3)
				return false;
			let condition = inst.GetOperand(0);
			if (condition is Constant)
				return ProcessConstantBranch(inst);
			let ifTrue = inst.GetSuccessor(0), ifFalse = inst.GetSuccessor(1);
			if (ifTrue == ifFalse)
				return false;
			let context = inst.Context;
			bool changed = PropagateEquality(condition, context.GetBool(true), .(BasicBlockEdge(inst.mParent, ifTrue)));
			changed |= PropagateEquality(condition, context.GetBool(false), .(BasicBlockEdge(inst.mParent, ifFalse)));
			return changed;
		case .Switch:
			let numEdges = scope Dictionary<BasicBlock, int>();
			for (int i < inst.NumSuccessors)
				numEdges[inst.GetSuccessor(i)] = numEdges.GetValueOrDefault(inst.GetSuccessor(i)) + 1;
			bool changed = false;
			for (int i < inst.NumCases)
			{
				// With other edges to the same block, the value is not known there.
				let dest = inst.GetSuccessor(i + 1);
				if (numEdges[dest] == 1)
					changed |= PropagateEquality(inst.GetOperand(0), inst.GetCaseValue(i), .(BasicBlockEdge(inst.mParent, dest)));
			}
			return changed;
		case .Call:
			let call = (CallBase)inst;
			if (call.IntrinsicID == .Assume)
				return ProcessAssume(call);
			if ((call.IntrinsicID == .MaskedLoad) && ProcessMaskedLoad(call))
				return true;
		default:
		}

		if (inst.mType.IsVoid)
			return false;
		let nextNumber = mNumbers.NextNumber;
		let number = mNumbers.GetOrAdd(inst);
		// These are never equal to another one, and a new number has no other value.
		if ((inst is AllocaInst) || inst.IsTerminator || (inst is PHINode) || (number >= nextNumber))
		{
			mLeaders.Insert(number, inst, inst.mParent);
			return false;
		}
		let leader = FindLeader(inst.mParent, number);
		if (leader == null)
		{
			mLeaders.Insert(number, inst, inst.mParent);
			return false;
		}
		if (leader == inst)
			return false;
		Local.PatchReplacementInstruction(inst, leader);
		inst.ReplaceAllUsesWith(leader);
		InvalidatePointer(leader);
		SalvageAndRemove(inst);
		return true;
	}

	int ReplaceDominatedUses(Value from, Value to, Scope region, bool checkPointers)
	{
		let layout = mTree.mRootNode.mBlock.mFunc.mModule.mDataLayout;
		return Local.ReplaceUsesWithIf(from, to, scope (use) =>
			region.Dominates(mTree, use) && (!checkPointers || Loads.CanReplacePointersInUseIfEqual(use, to, layout)));
	}

	/// The two values are equal in some region, so uses there can be replaced, and more follows from it.
	bool PropagateEquality(Value a, Value b, Scope region)
	{
		let worklist = scope List<(Value a, Value b)>();
		worklist.Add((a, b));
		bool changed = false;
		// Blocks at whose start the equality holds. A block with other predecessors is not one of them.
		let dominated = scope List<BasicBlock>();
		if (region.mEdge.HasValue)
		{
			if (region.mEdge.Value.mEnd.SinglePredecessor != null)
				dominated.Add(region.mEdge.Value.mEnd);
		}
		else
		{
			for (let child in mTree.GetNode(region.mInst.mParent).mChildren)
				dominated.Add(child.mBlock);
		}
		let layout = mTree.mRootNode.mBlock.mFunc.mModule.mDataLayout;
		let context = a.Context;

		while (!worklist.IsEmpty)
		{
			var (from, to) = worklist.PopBack();
			if ((from == to) || ((from is Constant) && (to is Constant)))
				continue;
			// Prefer constants, then arguments, and of two instructions the one with the lower number, which tends to
			// come first.
			if ((from is Constant) || ((from is Argument) && !(to is Constant)))
				Swap!(from, to);
			var number = mNumbers.GetOrAdd(from);
			if (((from is Argument) && (to is Argument)) || ((from is Instruction) && (to is Instruction)))
			{
				let toNumber = mNumbers.GetOrAdd(to);
				if (number < toNumber)
				{
					Swap!(from, to);
					number = toNumber;
				}
			}

			// An instruction might not dominate the region, only its uses that are replaced below are sure to be fine.
			if (!(to is Instruction) && Loads.CanReplacePointersIfEqual(from, to, layout))
			{
				for (let block in dominated)
					mLeaders.Insert(number, to, block);
			}
			// The only use is the comparison that this comes from.
			if (!from.HasOneUse && (ReplaceDominatedUses(from, to, region, true) > 0))
			{
				changed = true;
				mDependence?.InvalidatePointer(from);
			}

			// Equal to true or false.
			let constant = to as ConstantInt;
			if ((constant == null) || !to.mType.IsInteger || (to.mType.BitWidth != 1))
				continue;
			let isTrue = !constant.IsNullValue;
			Value left = null, right = null;
			let isBoth = isTrue ? Match(from, m_LogicalAnd(m_Value(ref left), m_Value(ref right)))
				: Match(from, m_LogicalOr(m_Value(ref left), m_Value(ref right)));
			if (isBoth)
			{
				worklist.Add((left, to));
				worklist.Add((right, to));
				continue;
			}
			if (let compare = from as CmpInst)
			{
				let op0 = compare.GetOperand(0), op1 = compare.GetOperand(1);
				if (compare.IsEquivalence(!isTrue))
					worklist.Add((op0, op1));
				// The inverse comparison has the inverse result.
				let inverse = context.GetBool(!isTrue);
				let nextNumber = mNumbers.NextNumber;
				let inverseNumber = mNumbers.GetOrAddCompare(compare.mOpcode, compare.mPredicate.Inverse, op0, op1);
				if (inverseNumber < nextNumber)
				{
					let leaders = scope List<(Value value, BasicBlock block)>();
					leaders.AddRange(mLeaders.Get(inverseNumber));
					let start = region.mEdge.HasValue ? region.mEdge.Value.mStart : region.mInst.mParent;
					let end = region.mEdge.HasValue ? region.mEdge.Value.mEnd : region.mInst.mParent;
					for (let leader in leaders)
					{
						if (!mTree.Dominates(leader.block, start) && !mTree.Dominates(end, leader.block))
							continue;
						if (!(leader.value is Instruction))
							continue;
						changed |= ReplaceDominatedUses(leader.value, inverse, region, false) > 0;
						mDependence?.InvalidatePointer(leader.value);
					}
				}
				for (let block in dominated)
					mLeaders.Insert(inverseNumber, inverse, block);
				continue;
			}
			if (Match(from, m_NUWTrunc(m_Value(ref left))))
				worklist.Add((left, context.GetInt(left.mType, isTrue ? 1 : 0)));
			else if (Match(from, m_Not(m_Value(ref left))))
				worklist.Add((left, context.GetInt(left.mType, isTrue ? 0 : 1)));
		}
		return changed;
	}

	bool ProcessAssume(CallBase assume)
	{
		let condition = assume.GetOperand(0);
		if (let constant = condition as ConstantInt)
		{
			if (constant.IsNullValue)
			{
				// Undefined behavior. Blocks cannot be changed here, but a store to null says the same.
				let context = assume.Context;
				let store = new MemoryInst(.Store, context.VoidType, context.GetPoison(context.Int8Type), context.GetNull(context.GetPointer(0))) { mAlign = 1 };
				store.InsertBefore(assume);
				if (mUpdater != null)
				{
					MemoryUseOrDef next = null;
					for (var access = mUpdater.mMemory.GetBlock(assume.mParent)?.mFirst; access != null; access = access.mNext)
					{
						next = access as MemoryUseOrDef;
						if ((next != null) && !next.mInst.ComesBefore(store))
							break;
						next = null;
					}
					let access = (next != null) ? mUpdater.CreateBefore(store, null, next) : mUpdater.CreateInBlock(store, null, store.mParent, .BeforeTerminator);
					mUpdater.InsertDef((.)access);
				}
			}
			if (AssumeBundles.IsAssumeWithEmptyBundle(assume))
			{
				SalvageAndRemove(assume);
				return true;
			}
			return false;
		}
		// Undef or an expression.
		if (condition is Constant)
			return false;
		return PropagateEquality(condition, assume.Context.GetBool(true), .(assume));
	}

	// Dead blocks

	/// All that is only reachable through block is dead. The blocks stay, but phi nodes behind them get poison.
	void AddDeadBlock(BasicBlock root)
	{
		let newDead = scope List<BasicBlock>();
		let frontier = scope SetVector<BasicBlock>();
		newDead.Add(root);
		while (!newDead.IsEmpty)
		{
			let dead = newDead.PopBack();
			if (mDeadBlocks.Contains(dead))
				continue;
			let descendants = mTree.GetDescendants(dead, .. scope .());
			for (let block in descendants)
				mDeadBlocks.Add(block);
			for (let block in descendants)
			{
				for (let succ in block.GetSuccessors(.. scope .()))
				{
					if (mDeadBlocks.Contains(succ))
						continue;
					bool isDead = true;
					for (let pred in succ.GetPredecessors(.. scope .()))
						isDead &= mDeadBlocks.Contains(pred);
					if (isDead)
						newDead.Add(succ);
					else
						frontier.Add(succ);
				}
			}
		}

		for (let block in frontier)
		{
			if (mDeadBlocks.Contains(block))
				continue;
			// The dead edges need blocks of their own, as a load may be moved to the end of a predecessor.
			for (let pred in block.GetPredecessors(.. scope .()))
			{
				if (!mDeadBlocks.Contains(pred))
					continue;
				let terminator = pred.Terminator;
				int index = 0;
				while ((index < terminator.NumSuccessors) && (terminator.GetSuccessor(index) != block))
					index++;
				if ((index < terminator.NumSuccessors) && CriticalEdges.IsCritical(terminator, index))
				{
					if (let split = SplitCriticalEdge(pred, block))
						mDeadBlocks.Add(split);
				}
			}
			for (let pred in block.GetPredecessors(.. scope .()))
			{
				if (!mDeadBlocks.Contains(pred))
					continue;
				for (var inst = block.mFirst; inst.mOpcode == .PHI; inst = inst.mNext)
				{
					let phi = (PHINode)inst;
					for (int i < phi.NumIncoming)
					{
						if (phi.GetIncomingBlock(i) == pred)
							phi.SetIncomingValue(i, phi.Context.GetPoison(phi.mType));
					}
					mDependence?.InvalidatePointer(phi);
				}
			}
		}
	}

	bool ProcessConstantBranch(Instruction branch)
	{
		let ifTrue = branch.GetSuccessor(0), ifFalse = branch.GetSuccessor(1);
		let condition = branch.GetOperand(0) as ConstantInt;
		if ((ifTrue == ifFalse) || (condition == null))
			return false;
		var dead = condition.IsNullValue ? ifTrue : ifFalse;
		if (mDeadBlocks.Contains(dead))
			return false;
		if (dead.SinglePredecessor == null)
			dead = SplitCriticalEdge(branch.mParent, dead);
		AddDeadBlock(dead);
		return true;
	}

	// Loads

	bool ProcessLoad(MemoryInst load)
	{
		if ((mDependence == null) || !load.IsUnordered || load.IsVolatile || load.mType.IsTokenLike)
			return false;
		if (!load.HasUses)
		{
			SalvageAndRemove(load);
			return true;
		}
		let dependence = mDependence.GetDependency(load);
		if (dependence.IsNonLocal)
			return ProcessNonLocalLoad(load);
		if (!dependence.IsLocal)
			return false;
		if (!Analyze(load, dependence, load.Pointer, let available))
			return false;
		let value = available.Materialize(load, load);
		mControlFlow.OnReplace(load);
		load.ReplaceAllUsesWith(value);
		SalvageAndRemove(load);
		// The pointer may be loaded from or stored to now.
		InvalidatePointer(value);
		return true;
	}

	/// Of lanes that were just stored.
	bool ProcessMaskedLoad(CallBase load)
	{
		if (mDependence == null)
			return false;
		let dependence = mDependence.GetDependency(load);
		let store = dependence.IsDef ? dependence.mInst as CallBase : null;
		if ((store == null) || (store.IntrinsicID != .MaskedStore) || (store.GetOperand(2) != load.GetOperand(1)) || (store.GetOperand(0).mType != load.mType))
			return false;
		let select = new Instruction(.Select, load.mType, load.GetOperand(1), store.GetOperand(0), load.GetOperand(2));
		select.InsertBefore(load);
		mControlFlow.OnReplace(load);
		load.ReplaceAllUsesWith(select);
		SalvageAndRemove(load);
		return true;
	}

	/// A load from the location before from, without a change in between.
	Value FindDominatingLoad(MemoryLocation location, IRType type, Instruction from)
	{
		int numVisited = 0;
		let query = scope AAQuery(mAA);
		for (var inst = from; inst != null; )
		{
			if ((++numVisited > cMaxVisitedInsts) || query.GetModRefInfo(inst, location).IsMod)
				return null;
			if ((inst.mOpcode == .Load) && (((MemoryInst)inst).Pointer == location.mPtr) && (inst.mType == type))
				return inst;
			inst = inst.mPrev ?? inst.mParent.SinglePredecessor?.Terminator;
		}
		return null;
	}

	/// How to get the value of a load from what it depends on. address is what its pointer is in the block of that, or null.
	bool Analyze(MemoryInst load, MemDepResult dependence, Value address, out AvailableValue result)
	{
		result = default;
		let inst = dependence.mInst;
		let layout = load.Module.mDataLayout;
		let access = ((inst.mOpcode == .Load) || (inst.mOpcode == .Store)) ? (MemoryInst)inst : null;
		// An atomic load cannot take its value from a plain access.
		let isAtomicEnough = (access != null) && (access.IsAtomic || !load.IsAtomic);
		if (dependence.IsClobber)
		{
			if (address == null)
				return false;
			int offset = -1;
			if (access != null)
			{
				if (!isAtomicEnough || (access == load))
					return false;
				if (inst.mOpcode == .Store)
				{
					offset = VNCoercion.AnalyzeAccess(load.mType, address, access, layout);
					result = .(.Simple, access.GetOperand(0), offset);
				}
				else
				{
					// The analysis may know how the two overlap where the addresses do not tell.
					if (VNCoercion.CanCoerce(access, load.mType, load.Func))
						offset = Math.Max(mDependence.GetClobberOffset(access) ?? -1, -1);
					if (offset == -1)
						offset = VNCoercion.AnalyzeAccess(load.mType, address, access, layout);
					result = .(.Load, access, offset);
				}
			}
			else if (InstCast.IsMemIntrinsic(inst) && !load.IsAtomic)
			{
				offset = VNCoercion.AnalyzeMemIntrinsic(load.mType, address, (.)inst, layout);
				result = .(.MemIntrinsic, inst, offset);
			}
			return offset != -1;
		}

		// Fresh memory.
		if ((inst is AllocaInst) || ((inst as CallBase)?.IntrinsicID == .LifetimeStart))
		{
			result = .(.Simple, load.Context.GetUndef(load.mType));
			return true;
		}
		if (let initial = MemoryBuiltins.GetInitialValue(inst, mLibrary, load.mType))
		{
			result = .(.Simple, initial);
			return true;
		}
		if (access != null)
		{
			let value = (inst.mOpcode == .Store) ? inst.GetOperand(0) : inst;
			if (!isAtomicEnough || !VNCoercion.CanCoerce(value, load.mType, load.Func))
				return false;
			result = .((inst.mOpcode == .Store) ? .Simple : .Load, value);
			return true;
		}
		if (inst.mOpcode == .Select)
		{
			let location = MemoryLocation.Get(load);
			let ifTrue = FindDominatingLoad(location.WithPtr(inst.GetOperand(1)), load.mType, inst);
			if (ifTrue == null)
				return false;
			let ifFalse = FindDominatingLoad(location.WithPtr(inst.GetOperand(2)), load.mType, inst);
			if (ifFalse == null)
				return false;
			result = .(.Select, inst, 0, ifTrue, ifFalse);
			return true;
		}
		return false;
	}

	/// Merges the available values where they meet.
	Value ConstructSSA(MemoryInst load, List<AvailableInBlock> values)
	{
		let block = load.mParent;
		if ((values.Count == 1) && mTree.ProperlyDominates(values[0].mBlock, block))
			return values[0].Materialize(load);
		let updater = scope SSAUpdater();
		updater.Initialize(load.mType, load.Name);
		for (let available in values)
		{
			if ((available.mValue.mKind == .Undef) || (updater.FindValue(available.mBlock) != null))
				continue;
			// The load itself, reached around a loop. The updater finds that out.
			if ((available.mBlock == block) && (available.mValue.mValue == load) && ((available.mValue.mKind == .Simple) || (available.mValue.mKind == .Load)))
				continue;
			updater.AddAvailableValue(available.mBlock, available.Materialize(load));
		}
		return updater.GetValueInMiddleOfBlock(block);
	}

	bool ProcessNonLocalLoad(MemoryInst load)
	{
		let func = load.Func;
		// The sanitizers want to see every access.
		if (func.HasFnAttribute(.SanitizeAddress) || func.HasFnAttribute(.SanitizeHWAddress))
			return false;
		let dependences = scope List<MemoryDependence.BlockResult>();
		mDependence.GetNonLocalPointerDependency(load, dependences);
		if (dependences.Count > cMaxDependences)
			return false;
		if ((dependences.Count == 1) && !dependences[0].mResult.IsLocal)
			return false;

		// If the address becomes available in a predecessor, so may the load.
		bool changed = false;
		if (let gep = load.Pointer as GetElementPtrInst)
		{
			for (int i = 1; i < gep.NumOperands; i++)
			{
				if (let index = gep.GetOperand(i) as Instruction)
					changed |= PerformScalarPRE(index);
			}
		}

		let values = scope List<AvailableInBlock>();
		let unavailable = scope List<BasicBlock>();
		for (let dependence in dependences)
		{
			if (mDeadBlocks.Contains(dependence.mBlock))
			{
				values.Add(.(dependence.mBlock, .(.Undef)));
				continue;
			}
			if (dependence.mResult.IsLocal)
			{
				if (Analyze(load, dependence.mResult, dependence.mAddress, let available))
				{
					values.Add(.(dependence.mBlock, available));
					continue;
				}
			}
			unavailable.Add(dependence.mBlock);
		}
		if (values.IsEmpty)
			return changed;

		if (unavailable.IsEmpty)
		{
			let value = ConstructSSA(load, values);
			mControlFlow.OnReplace(load);
			load.ReplaceAllUsesWith(value);
			if (value is PHINode)
				Local.TakeName(value, load);
			if (let inst = value as Instruction)
			{
				if ((load.DebugLoc != null) && (load.mParent == inst.mParent))
					inst.DebugLoc = load.DebugLoc;
			}
			InvalidatePointer(value);
			SalvageAndRemove(load);
			return true;
		}

		if (!mOptions.mPRE || !mOptions.mLoadPRE || (!mOptions.mLoadInLoopPRE && (mLoops.GetLoop(load.mParent) != null)))
			return changed;
		return PerformLoopLoadPRE(load, values, unavailable) || PerformLoadPRE(load, values, unavailable) || changed;
	}

	/// Whether all ways to a block come from ones where the value is available.
	static bool IsFullyAvailable(BasicBlock start, Dictionary<BasicBlock, Availability> states)
	{
		let worklist = scope List<BasicBlock>();
		BasicBlock unavailable = null;
		int numSpeculations = 0;
		// Assume the best for blocks that are not known yet, until one says otherwise.
		worklist.Add(start);
		while (!worklist.IsEmpty)
		{
			let block = worklist.PopBack();
			if (!states.TryAdd(block, .Speculative))
			{
				if (states[block] == .Unavailable)
				{
					unavailable = block;
					break;
				}
				continue;
			}
			let preds = block.GetPredecessors(.. scope .());
			if ((++numSpeculations > cMaxSpeculations) || preds.IsEmpty)
			{
				states[block] = .Unavailable;
				unavailable = block;
				break;
			}
			worklist.AddRange(preds);
		}
		if (unavailable == null)
			return true;
		// Then it is not available in what comes behind that either.
		worklist.Clear();
		unavailable.GetSuccessors(worklist);
		while (!worklist.IsEmpty)
		{
			let block = worklist.PopBack();
			if (!states.TryGetValue(block, let state) || (state != .Speculative))
				continue;
			states[block] = .Unavailable;
			block.GetSuccessors(worklist);
		}
		return false;
	}

	/// The same load in the other successor of pred, so that putting it in pred makes both redundant.
	MemoryInst FindLoadToHoist(BasicBlock pred, BasicBlock loadBlock, MemoryInst load)
	{
		let terminator = pred.Terminator;
		if ((terminator.NumSuccessors != 2) || terminator.IsSpecialTerminator)
			return null;
		let other = terminator.GetSuccessor((terminator.GetSuccessor(0) == loadBlock) ? 1 : 0);
		if (other.SinglePredecessor == null)
			return null;
		int instsLeft = cMaxInstsPerBlock;
		for (let inst in other.Instructions)
		{
			if ((inst as CallBase)?.IntrinsicID == .Pseudoprobe)
				continue;
			if (--instsLeft == 0)
				return null;
			if (!inst.IsIdenticalTo(load))
				continue;
			// It must not depend on anything in its block, nor on being reached there.
			return (mDependence.GetDependency(inst).IsNonLocal && !mControlFlow.IsPreceded(inst)) ? (.)inst : null;
		}
		return null;
	}

	/// Inserts loads at the end of the given blocks, from the given addresses, and removes the load. In hoisted are loads
	/// that become redundant by this.
	void EliminatePartiallyRedundant(MemoryInst load, List<AvailableInBlock> values, List<(BasicBlock block, Value pointer)> inserted,
		Dictionary<BasicBlock, MemoryInst> hoisted)
	{
		for (let (block, pointer) in inserted)
		{
			let newLoad = new MemoryInst(.Load, load.mType, pointer) { mAlign = load.mAlign, mFlags = load.mFlags, mOrdering = load.mOrdering };
			if (load.mSyncScope != null)
				newLoad.mSyncScope = new .(load.mSyncScope);
			newLoad.InsertBefore(block.Terminator);
			block.mFunc.mSymbols.SetName(newLoad, scope $"{load.Name}.pre");
			newLoad.DebugLoc = load.DebugLoc;
			if (mUpdater != null)
			{
				let access = mUpdater.CreateInBlock(newLoad, null, block, .BeforeTerminator);
				if (let def = access as MemoryDef)
					mUpdater.InsertDef(def, true);
				else
					mUpdater.InsertUse((.)access, true);
			}
			// Other metadata is about what happens in the block of the load.
			let tags = AAMDNodes(load);
			if (!tags.IsEmpty)
				tags.ApplyTo(newLoad);
			for (let kind in MDKind[?](.InvariantLoad, .InvariantGroup, .Range))
			{
				if (let node = load.GetMetadata((.)kind))
					newLoad.SetMetadata((.)kind, node);
			}
			if (let group = load.GetMetadata((.)MDKind.AccessGroup))
			{
				if (mLoops.GetLoop(load.mParent) == mLoops.GetLoop(block))
					newLoad.SetMetadata((.)MDKind.AccessGroup, group);
			}
			values.Add(.(block, .(.Simple, newLoad)));
			mDependence.InvalidatePointer(pointer);

			if (hoisted == null)
				continue;
			if (!hoisted.TryGetValue(block, let oldLoad))
				continue;
			mControlFlow.OnInsert(newLoad, block);
			Local.CombineMetadataForCSE(newLoad, oldLoad, false);
			oldLoad.ReplaceAllUsesWith(newLoad);
			for (var available in ref values)
			{
				for (let part in Value*[?](&available.mValue.mValue, &available.mValue.mIfTrue, &available.mValue.mIfFalse))
				{
					if (*part == oldLoad)
						*part = newLoad;
				}
			}
			let number = mNumbers.Get(oldLoad);
			if (number != 0)
				mLeaders.Erase(number, oldLoad, oldLoad.mParent);
			Remove(oldLoad);
		}

		let value = ConstructSSA(load, values);
		mControlFlow.OnReplace(load);
		load.ReplaceAllUsesWith(value);
		if (value is PHINode)
			Local.TakeName(value, load);
		if (let inst = value as Instruction)
			inst.DebugLoc = load.DebugLoc;
		InvalidatePointer(value);
		SalvageAndRemove(load);
	}

	/// Loads in the predecessors where the value is not available, if that does not make any way longer.
	bool PerformLoadPRE(MemoryInst load, List<AvailableInBlock> values, List<BasicBlock> unavailable)
	{
		// Go up to where control flow meets. Execution must get from there to the load, or the load has to be safe.
		let blockers = scope HashSet<BasicBlock>();
		for (let block in unavailable)
			blockers.Add(block);
		var block = load.mParent;
		bool mustBeSafe = mControlFlow.IsPreceded(load);
		while (block.SinglePredecessor != null)
		{
			block = block.SinglePredecessor;
			// An unreachable loop, a change of the memory, or a way that does not lead to the load.
			if ((block == load.mParent) || blockers.Contains(block) || (block.Terminator.NumSuccessors != 1))
				return false;
			mustBeSafe |= mControlFlow.HasSpecial(block);
		}

		let states = scope Dictionary<BasicBlock, Availability>();
		for (let available in values)
			states[available.mBlock] = .Available;
		for (let blocker in unavailable)
			states[blocker] = .Unavailable;
		let inserted = scope List<(BasicBlock block, Value pointer)>();
		let toSplit = scope List<BasicBlock>();
		let hoisted = scope Dictionary<BasicBlock, MemoryInst>();
		let hoistedOrder = scope List<BasicBlock>();
		for (let pred in block.GetPredecessors(.. scope .()))
		{
			let terminator = pred.Terminator;
			if (terminator.IsEHPad)
				return false;
			if (IsFullyAvailable(pred, states))
				continue;
			if (terminator.NumSuccessors == 1)
			{
				if (!inserted.Contains((pred, null)))
					inserted.Add((pred, null));
				continue;
			}
			if ((terminator.mOpcode == .IndirectBr) || block.IsEHPad)
				return false;
			// Splitting a back edge would make the loop harder to handle.
			if (!mOptions.mSplitBackedge && mTree.Dominates(block, pred))
				return false;
			if (let other = FindLoadToHoist(pred, block, load))
			{
				if (hoisted.TryAdd(pred, other))
					hoistedOrder.Add(pred);
				else
					hoisted[pred] = other;
			}
			else
				toSplit.Add(pred);
		}
		// More than one new load would make the code larger.
		if (inserted.Count + toSplit.Count > 1)
			return false;

		if (mustBeSafe)
		{
			if (!toSplit.IsEmpty && !ValueTracking.IsSafeToSpeculativelyExecute(load, block.FirstNonPhi, mAssumptions, mTree))
				return false;
			for (let (pred, _) in inserted)
			{
				if (!ValueTracking.IsSafeToSpeculativelyExecute(load, pred.Terminator, mAssumptions, mTree))
					return false;
			}
			for (let pred in hoistedOrder)
			{
				if (!ValueTracking.IsSafeToSpeculativelyExecute(load, pred.Terminator, mAssumptions, mTree))
					return false;
			}
		}

		for (let pred in toSplit)
			inserted.Add((SplitCriticalEdge(pred, block), null));
		for (let pred in hoistedOrder)
			inserted.Add((pred, null));

		// Compute the address in the predecessors.
		let layout = load.Module.mDataLayout;
		let newInsts = scope List<Instruction>();
		for (var entry in ref inserted)
		{
			var pointer = load.Pointer;
			for (var current = load.mParent; (pointer != null) && (current != block); current = current.SinglePredecessor)
				pointer = scope PHITransAddr(pointer, layout, mAssumptions).TranslateWithInsertion(current, current.SinglePredecessor, mTree, newInsts);
			if (pointer != null)
				pointer = scope PHITransAddr(pointer, layout, mAssumptions).TranslateWithInsertion(block, entry.block, mTree, newInsts);
			if (pointer == null)
			{
				while (!newInsts.IsEmpty)
					newInsts.PopBack().EraseFromParent();
				return !toSplit.IsEmpty;
			}
			entry.pointer = pointer;
		}
		for (let inst in newInsts)
		{
			// The address computations were not there in the source.
			inst.DebugLoc = null;
			mNumbers.GetOrAdd(inst);
		}
		EliminatePartiallyRedundant(load, values, inserted, hoisted);
		return true;
	}

	/// For a load at the start of a loop whose memory only changes in a block that is not always executed: loads before the
	/// loop and in that block.
	bool PerformLoopLoadPRE(MemoryInst load, List<AvailableInBlock> values, List<BasicBlock> unavailable)
	{
		let loop = mLoops.GetLoop(load.mParent);
		if ((loop == null) || (loop.Header != load.mParent))
			return false;
		let preheader = loop.Preheader, latch = loop.Latch;
		if ((preheader == null) || (latch == null))
			return false;
		let pointer = load.Pointer;
		if (!loop.IsInvariant(pointer) || mControlFlow.IsPreceded(load))
			return false;
		BasicBlock loopBlock = null;
		for (let blocker in unavailable)
		{
			if (!loop.Contains(blocker))
				continue;
			if ((loopBlock != null) || (mLoops.GetLoop(blocker) != loop) || mTree.Dominates(blocker, latch))
				return false;
			// The load goes in front of the terminator, so that must not change the memory.
			if (blocker.Terminator.MayWriteMemory)
				return false;
			loopBlock = blocker;
		}
		// The memory must still be there in that block.
		if ((loopBlock == null) || pointer.CanBeFreed)
			return false;
		let inserted = scope List<(BasicBlock block, Value pointer)>();
		inserted.Add((loopBlock, pointer));
		inserted.Add((preheader, pointer));
		EliminatePartiallyRedundant(load, values, inserted, null);
		return true;
	}

	// Partial redundancy of other instructions

	bool PerformPRE(IRFunction func)
	{
		bool changed = false;
		for (let block in GetDepthFirstOrder(func.mFirst, .. scope .()))
		{
			if (block.IsEntry || block.IsEHPad)
				continue;
			for (var inst = block.mFirst; inst != null; )
			{
				let next = inst.mNext;
				changed |= PerformScalarPRE(inst);
				inst = next;
			}
		}
		bool split = false;
		while (!mToSplit.IsEmpty)
		{
			let edge = mToSplit.PopBack();
			split |= CriticalEdges.Split(edge.terminator, edge.index, SplitOptions) != null;
		}
		if (split)
			OnSplit();
		return changed || split;
	}

	/// Every block before those that are first reached through it.
	static void GetDepthFirstOrder(BasicBlock entry, List<BasicBlock> order)
	{
		let visited = scope HashSet<BasicBlock>();
		let stack = scope List<BasicBlock>();
		stack.Add(entry);
		while (!stack.IsEmpty)
		{
			let block = stack.PopBack();
			if (!visited.Add(block))
				continue;
			order.Add(block);
			let start = stack.Count;
			block.GetSuccessors(stack);
			GraphUtils.Reverse(stack, start);
		}
	}

	/// Puts a copy of an instruction of block at the end of pred, with operands that are available there.
	Instruction InsertCopy(Instruction inst, BasicBlock pred, BasicBlock block)
	{
		let operands = scope List<Value>();
		for (int i < inst.NumOperands)
		{
			let operand = inst.GetOperand(i);
			if ((operand is Argument) || (operand is Constant))
			{
				operands.Add(operand);
				continue;
			}
			let number = mNumbers.Get(operand);
			// It may be the result of an earlier transformation that has no number yet.
			if (number == 0)
				return null;
			let leader = FindLeader(pred, mNumbers.Translate(pred, block, number));
			if (leader == null)
				return null;
			operands.Add(leader);
		}
		let copy = inst.Clone();
		for (int i < operands.Count)
			copy.SetOperand(i, operands[i]);
		copy.InsertBefore(pred.Terminator);
		pred.mFunc.mSymbols.SetName(copy, ".pre");
		copy.DebugLoc = inst.DebugLoc;
		mControlFlow.OnInsert(copy, pred);
		mLeaders.Insert(mNumbers.GetOrAdd(copy), copy, pred);
		return copy;
	}

	/// If all predecessors but at most one have the value, computes it there and replaces the instruction by a phi node.
	bool PerformScalarPRE(Instruction inst)
	{
		if ((inst is AllocaInst) || inst.IsTerminator || (inst is PHINode) || inst.mType.IsVoid || inst.MayReadMemory || inst.MayHaveSideEffects
			|| inst.mType.IsTokenLike)
			return false;
		// Comparisons should stay next to branches, and addresses next to their uses, where they become a part of them.
		if ((inst is CmpInst) || (inst is GetElementPtrInst))
			return false;
		if (((inst as CallBase) != null) && ((CallBase)inst).IsInlineAsm)
			return false;

		let number = mNumbers.Get(inst);
		let block = inst.mParent;
		if (mOrder.IsEmpty)
		{
			for (let each in GraphUtils.GetReversePostOrder(block.mFunc.mFirst, .. scope .()))
				mOrder[each] = @each.Index;
		}
		int numWith = 0;
		BasicBlock missing = null;
		let incoming = scope List<(Value value, BasicBlock block)>();
		for (let pred in block.GetPredecessors(.. scope .()))
		{
			// Numbers from a back edge would be those of the iteration before.
			if (!mTree.IsReachable(pred) || (mOrder[pred] >= mOrder[block]))
				return false;
			let leader = FindLeader(pred, mNumbers.Translate(pred, block, number));
			if (leader == inst)
				return false;
			incoming.Add((leader, pred));
			if (leader != null)
				numWith++;
			else if (missing != null)
				return false;
			else
				missing = pred;
		}
		if (numWith == 0)
			return false;

		Instruction copy = null;
		if (missing != null)
		{
			if (!ValueTracking.IsSafeToSpeculativelyExecute(inst) && mControlFlow.IsPreceded(inst))
				return false;
			let terminator = missing.Terminator;
			if (terminator.mOpcode == .IndirectBr)
				return false;
			int index = 0;
			while (terminator.GetSuccessor(index) != block)
				index++;
			if (CriticalEdges.IsCritical(terminator, index))
			{
				mToSplit.Add((terminator, index));
				return false;
			}
			copy = InsertCopy(inst, missing, block);
			if (copy == null)
				return false;
		}

		let phi = new PHINode(inst.mType);
		phi.InsertBefore(block.mFirst);
		block.mFunc.mSymbols.SetName(phi, scope $"{inst.Name}.pre-phi");
		for (let (value, pred) in incoming)
		{
			if (value != null)
				Local.PatchReplacementInstruction(inst, value);
			phi.AddIncoming(value ?? copy, pred);
		}
		mNumbers.Add(phi, number);
		// The phi node has the number now, which translates to something else.
		mNumbers.ForgetTranslation(number, block);
		mLeaders.Insert(number, phi, block);
		phi.DebugLoc = inst.DebugLoc;
		inst.ReplaceAllUsesWith(phi);
		InvalidatePointer(phi);
		mLeaders.Erase(number, inst, block);
		Remove(inst);
		return true;
	}
}
