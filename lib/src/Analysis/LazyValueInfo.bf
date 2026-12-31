// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/LazyValueInfo.cpp and llvm/include/llvm/Analysis/LazyValueInfo.h
using System;
using System.Collections;
using System.Diagnostics;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Support;

namespace BeefLLVM.Analysis;

/// Finds what is known about values at the end of blocks and on edges, as far as someone asks.
class LazyValueInfo : IAnalysis<LazyValueInfo>, IValueWatcher
{
	const int cMaxProcessedPerValue = 500;
	typealias Lattice = ValueLatticeElement;

	struct Query : IHashable, this(BasicBlock mBlock, Value mValue)
	{
		public int GetHashCode() => (int)Internal.UnsafeCastToPtr(mBlock) &* 31 &+ (int)Internal.UnsafeCastToPtr(mValue) / 16;
		public static bool operator==(Self a, Self b) => (a.mBlock == b.mBlock) && (a.mValue == b.mValue);
	}

	class BlockEntry
	{
		public Dictionary<Value, Lattice> mLattices = new .() ~ delete _;
		public HashSet<Value> mOverdefined = new .() ~ delete _;
		/// Pointers that something is loaded from or stored to; null if not computed.
		public HashSet<Value> mNonNull ~ delete _;
		/// The value on every edge into the block, if these are tracked.
		public Dictionary<Value, Dictionary<BasicBlock, Lattice>> mByPred ~ DeletePreds(_);

		static void DeletePreds(Dictionary<Value, Dictionary<BasicBlock, Lattice>> map)
		{
			if (map != null)
				DeleteDictionaryAndValues!(map);
		}
	}

	readonly Context mContext;
	readonly AssumptionCache mAssumptions;
	readonly DataLayout mLayout;
	readonly IRFunction mGuard;
	/// Separate ranges for the predecessors of a block (lvi-per-pred-ranges).
	readonly bool mPerPredRanges;
	Dictionary<BasicBlock, BlockEntry> mBlocks = new .() ~ DeleteDictionaryAndValues!(_);
	/// What must be solved before the first query. The last is next.
	List<Query> mStack = new .() ~ delete _;
	HashSet<Query> mOnStack = new .() ~ delete _;

	public static LazyValueInfo Run(IRFunction func, AnalysisManager analyses) =>
		new .(func, analyses.Get<AssumptionCache>(func), analyses.HasFlag("lvi-per-pred-ranges"));
	public static bool DependsOnlyOnCFG => false;
	public static bool IsStateless => false;

	public this(IRFunction func, AssumptionCache assumptions, bool perPredRanges = false)
	{
		mContext = func.Context;
		mAssumptions = assumptions;
		mLayout = func.DataLayout;
		mGuard = func.mModule.GetFunction("llvm.experimental.guard");
		mPerPredRanges = perPredRanges;
		mContext.mWatchers.Add(this);
	}

	public ~this()
	{
		mContext.mWatchers.Remove(this);
	}

	SimplifyQuery SimpleQuery() => .(mLayout);

	// The cache

	BlockEntry GetEntry(BasicBlock block)
	{
		if (!mBlocks.TryGetValue(block, var entry))
		{
			entry = new .();
			if (mPerPredRanges)
				entry.mByPred = new .();
			mBlocks[block] = entry;
			block.mIsWatched = true;
		}
		return entry;
	}

	void Insert(Value value, BasicBlock block, Lattice result)
	{
		let entry = GetEntry(block);
		if (result.IsOverdefined)
			entry.mOverdefined.Add(value);
		else
			entry.mLattices[value] = result;
		value.mIsWatched = true;
	}

	void InsertPreds(Value value, BasicBlock block, Dictionary<BasicBlock, Lattice> byPred)
	{
		let entry = GetEntry(block);
		if (entry.mByPred.TryAdd(value, let _, var place))
		{
			let copy = new Dictionary<BasicBlock, Lattice>();
			for (let (pred, lattice) in byPred)
				copy[pred] = lattice;
			*place = copy;
		}
		value.mIsWatched = true;
	}

	bool TryGetCached(Value value, BasicBlock block, out Lattice result)
	{
		result = default;
		if (!mBlocks.TryGetValue(block, let entry))
			return false;
		if (entry.mOverdefined.Contains(value))
		{
			result = .Overdefined;
			return true;
		}
		return entry.mLattices.TryGetValue(value, out result);
	}

	/// A value is replaced or goes away.
	public void Forget(Value value)
	{
		if (let block = value as BasicBlock)
		{
			EraseBlock(block);
			return;
		}
		for (let entry in mBlocks.Values)
		{
			entry.mLattices.Remove(value);
			entry.mOverdefined.Remove(value);
			entry.mNonNull?.Remove(value);
			if ((entry.mByPred != null) && (entry.mByPred.GetAndRemove(value) case .Ok(let pair)))
				delete pair.value;
		}
	}

	public void EraseBlock(BasicBlock block)
	{
		if (mPerPredRanges)
		{
			for (let entry in mBlocks.Values)
			{
				for (let ranges in entry.mByPred.Values)
					delete ranges;
				entry.mByPred.Clear();
			}
		}
		if (mBlocks.GetAndRemove(block) case .Ok(let pair))
			delete pair.value;
	}

	public void Clear()
	{
		for (let entry in mBlocks.Values)
			delete entry;
		mBlocks.Clear();
	}

	/// An edge that led to oldSuccessor now leads to newSuccessor. Values may be known better behind the former.
	public void ThreadEdge(BasicBlock oldSuccessor, BasicBlock newSuccessor)
	{
		if (!mBlocks.TryGetValue(oldSuccessor, let start))
			return;
		if (start.mOverdefined.IsEmpty)
			return;
		let values = scope List<Value>(start.mOverdefined.GetEnumerator());
		let work = scope List<BasicBlock>()..Add(oldSuccessor);
		while (!work.IsEmpty)
		{
			let block = work.PopBack();
			if (block == newSuccessor)
				continue;
			if (!mBlocks.TryGetValue(block, let entry))
				continue;
			if (entry.mOverdefined.IsEmpty)
				continue;
			bool changed = false;
			for (let value in values)
				changed |= entry.mOverdefined.Remove(value);
			if (changed)
				block.GetSuccessors(work);
		}
	}

	// Solving
	//
	// Functions that return a nullable result give null if they have pushed another query that must be solved first.

	void Solve()
	{
		let starting = scope List<Query>(mStack.GetEnumerator());
		int count = 0;
		while (!mStack.IsEmpty)
		{
			if (++count > cMaxProcessedPerValue)
			{
				for (let query in starting)
					Insert(query.mValue, query.mBlock, .Overdefined);
				mOnStack.Clear();
				mStack.Clear();
				return;
			}
			let query = mStack.Back;
			let result = SolveInBlock(query.mValue, query.mBlock);
			if (!result.HasValue)
				continue;
			Insert(query.mValue, query.mBlock, result.Value);
			mStack.PopBack();
			mOnStack.Remove(query);
		}
	}

	Lattice? GetBlockValue(Value value, BasicBlock block, Instruction context)
	{
		if (let constant = value as Constant)
			return Lattice.Get(constant);
		if (TryGetCached(value, block, var cached))
		{
			IntersectAssumptions(value, ref cached, context);
			return cached;
		}
		let query = Query(block, value);
		if (!mOnStack.Add(query))
			return Lattice.Overdefined;
		mStack.Add(query);
		return null;
	}

	static Lattice GetFromMetadata(Instruction inst)
	{
		if (let call = inst as CallBase)
		{
			let range = call.Range;
			if (range.HasValue)
				return .Range(range.Value);
		}
		if ((inst is CallBase) || (inst.mOpcode == .Load))
		{
			let ranges = inst.GetMetadata((.)MDKind.Range);
			if ((ranges != null) && inst.mType.IsInteger)
				return .Range(ConstantRange.GetConstantRangeFromMetadata(ranges));
		}
		return .Overdefined;
	}

	Lattice? SolveInBlock(Value value, BasicBlock block)
	{
		let inst = value as Instruction;
		if ((inst == null) || (inst.mParent != block))
			return SolveNonLocal(value, block);
		if (let phi = inst as PHINode)
			return SolvePhi(phi, block);
		if (inst.mOpcode == .Select)
			return SolveSelect(inst, block);
		if (inst.mType.IsPointer && ValueTracking.IsKnownNonZero(inst, SimpleQuery()))
			return Lattice.Not(Constant.NullValue(inst.mType));
		if (inst.mType.IsIntOrIntVector)
		{
			if (inst.mOpcode.IsCast)
				return SolveCast(inst, block);
			if (inst.mOpcode.IsBinaryOp)
				return SolveBinary(inst, inst.mOpcode, CanWrap(inst.mOpcode) ? inst.NoWrapKind : .None, block);
			if (inst.mOpcode == .InsertElement)
				return SolveInsertElement(inst, block);
			if (inst.mOpcode == .ExtractValue)
				return SolveExtractValue(inst, block);
			if ((let call = inst as CallBase) && (call.IntrinsicID != .None))
				return SolveIntrinsic(call, block);
		}
		return GetFromMetadata(inst);
	}

	static void AddNonNull(Value pointer, HashSet<Value> set, bool isDereferenced = true)
	{
		if (pointer.mType.AddressSpace == 0)
			set.Add(isDereferenced ? ValueTracking.GetUnderlyingObject(pointer) : pointer.StripInBoundsOffsets());
	}

	static void AddNonNullPointers(Instruction inst, HashSet<Value> set)
	{
		if ((inst.mOpcode == .Load) || (inst.mOpcode == .Store))
			AddNonNull(((MemoryInst)inst).Pointer, set);
		else if (InstCast.IsMemIntrinsic(inst))
		{
			let call = (CallBase)inst;
			let length = call.GetOperand(2) as ConstantInt;
			if (call.IsVolatileIntrinsic || (length == null) || length.mValue.IsZero)
				return;
			AddNonNull(call.GetOperand(0), set);
			if (call.IsMemTransfer)
				AddNonNull(call.GetOperand(1), set);
		}
		else if (let call = inst as CallBase)
		{
			for (int i < call.mNumArgs)
			{
				if (call.GetOperand(i).mType.IsPointer && call.ParamHasNonNullAttr(i, false))
					AddNonNull(call.GetOperand(i), set, false);
			}
		}
	}

	bool IsNonNullAtEnd(Value value, BasicBlock block)
	{
		if (IRFunction.IsNullPointerDefined(block.mFunc, value.mType.AddressSpace))
			return false;
		let entry = GetEntry(block);
		if (entry.mNonNull == null)
		{
			entry.mNonNull = new .();
			for (let inst in block.Instructions)
				AddNonNullPointers(inst, entry.mNonNull);
			for (let pointer in entry.mNonNull)
				pointer.mIsWatched = true;
		}
		return entry.mNonNull.Contains(value.StripInBoundsOffsets());
	}

	Lattice? SolveNonLocal(Value value, BasicBlock block)
	{
		if (block.IsEntry)
		{
			let range = (value as Argument)?.Range;
			return range.HasValue ? Lattice.Range(range.Value) : Lattice.Overdefined;
		}
		Lattice result = default;
		let byPred = scope Dictionary<BasicBlock, Lattice>();
		for (let pred in block.GetPredecessors(.. scope .()))
		{
			// A loop of one block does not change what comes from outside.
			if (pred == block)
				continue;
			let edge = GetEdgeValue(value, pred, block);
			if (!edge.HasValue)
				return null;
			result.MergeIn(edge.Value);
			if (result.IsOverdefined)
				return result;
			byPred.TryAdd(pred, edge.Value);
		}
		if (mPerPredRanges)
			InsertPreds(value, block, byPred);
		return result;
	}

	Lattice? SolvePhi(PHINode phi, BasicBlock block)
	{
		Lattice result = default;
		let byPred = scope Dictionary<BasicBlock, Lattice>();
		for (int i < phi.NumIncoming)
		{
			let edge = GetEdgeValue(phi.GetIncomingValue(i), phi.GetIncomingBlock(i), block, phi);
			if (!edge.HasValue)
				return null;
			result.MergeIn(edge.Value);
			if (result.IsOverdefined)
				return result;
			byPred.TryAdd(phi.GetIncomingBlock(i), edge.Value);
		}
		if (mPerPredRanges)
			InsertPreds(phi, block, byPred);
		return result;
	}

	/// Uses assumptions and guards in the block of the instruction context.
	void IntersectAssumptions(Value value, ref Lattice lattice, Instruction context)
	{
		let inst = context ?? value as Instruction;
		if (inst == null)
			return;
		let block = inst.mParent;
		for (let element in mAssumptions.AssumptionsFor(value))
		{
			let assume = element.mAssume;
			if ((assume == null) || (assume.mParent != block) || !ValueTracking.IsValidAssumeForContext(assume, inst))
				continue;
			lattice = lattice.Intersect(GetFromCondition(value, assume.GetOperand(0), true, false).Value);
		}
		if ((mGuard != null) && mGuard.HasUses)
		{
			for (var before = inst.mPrev; before != null; before = before.mPrev)
			{
				if (InstCast.IsGuard(before))
					lattice = lattice.Intersect(GetFromCondition(value, before.GetOperand(0), true, false).Value);
			}
		}
		if (lattice.IsOverdefined && value.mType.IsPointer && (block.Terminator == inst) && IsNonNullAtEnd(value, block))
			lattice = .Not(Constant.NullValue(value.mType));
	}

	Lattice? SolveSelect(Instruction select, BasicBlock block)
	{
		let first = GetBlockValue(select.GetOperand(1), block, select);
		if (!first.HasValue)
			return null;
		let second = GetBlockValue(select.GetOperand(2), block, select);
		if (!second.HasValue)
			return null;
		var ifTrue = first.Value, ifFalse = second.Value;
		if (ifTrue.IsConstantRange() || ifFalse.IsConstantRange())
		{
			let rangeA = ifTrue.AsConstantRange(select.mType), rangeB = ifFalse.AsConstantRange(select.mType);
			Value left = null, right = null;
			let flavor = ValueTracking.MatchSelectPattern(select, ref left, ref right).mFlavor;
			let a = select.GetOperand(1), b = select.GetOperand(2);
			if (((left == a) && (right == b)) || ((right == a) && (left == b)))
			{
				ConstantRange? range = null;
				switch (flavor)
				{
				case .SMin: range = rangeA.SMin(rangeB);
				case .UMin: range = rangeA.UMin(rangeB);
				case .SMax: range = rangeA.SMax(rangeB);
				case .UMax: range = rangeA.UMax(rangeB);
				default:
				}
				if (range.HasValue)
					return Lattice.Range(range.Value, ifTrue.IsRangeOrUndef || ifFalse.IsRangeOrUndef);
			}
			if (flavor == .Abs)
			{
				if (left == a)
					return Lattice.Range(rangeA.Abs(), ifTrue.IsRangeOrUndef);
				if (left == b)
					return Lattice.Range(rangeB.Abs(), ifFalse.IsRangeOrUndef);
			}
			if (flavor == .NAbs)
			{
				let zero = ConstantRange(APInt(rangeA.BitWidth, 0));
				if (left == a)
					return Lattice.Range(zero.Sub(rangeA.Abs()), ifFalse.IsRangeOrUndef);
				if (left == b)
					return Lattice.Range(zero.Sub(rangeB.Abs()), ifFalse.IsRangeOrUndef);
			}
		}
		// The condition says something about the values where they are chosen.
		let condition = select.GetOperand(0);
		if (ValueTracking.IsGuaranteedNotToBeUndef(condition, mAssumptions))
		{
			ifTrue = ifTrue.Intersect(GetFromCondition(select.GetOperand(1), condition, true, false).Value);
			ifFalse = ifFalse.Intersect(GetFromCondition(select.GetOperand(2), condition, false, false).Value);
		}
		ifTrue.MergeIn(ifFalse);
		return ifTrue;
	}

	ConstantRange? GetRange(Value value, Instruction context, BasicBlock block)
	{
		let result = GetBlockValue(value, block, context);
		if (!result.HasValue)
			return null;
		return result.Value.AsConstantRange(value.mType);
	}

	Lattice? SolveCast(Instruction cast, BasicBlock block)
	{
		if ((cast.mOpcode != .Trunc) && (cast.mOpcode != .SExt) && (cast.mOpcode != .ZExt))
			return Lattice.Overdefined;
		let range = GetRange(cast.GetOperand(0), cast, block);
		if (!range.HasValue)
			return null;
		let width = cast.mType.ScalarSizeInBits;
		if (cast.mOpcode == .Trunc)
			return Lattice.Range(range.Value.Truncate(width, cast.NoWrapKind));
		return Lattice.Range(range.Value.CastOp(cast.mOpcode, width));
	}

	static bool CanWrap(Opcode opcode) => (opcode == .Add) || (opcode == .Sub) || (opcode == .Mul) || (opcode == .Shl);

	static ConstantRange Apply(Opcode opcode, InstFlags noWrap, ConstantRange a, ConstantRange b) =>
		(noWrap != .None) ? a.OverflowingBinaryOp(opcode, b, noWrap) : a.BinaryOp(opcode, b);

	/// An operation with a select of two constants for each case of its condition.
	Lattice? ThreadOverSelect(Value value, ConstantRange range, Value other, bool isLeft, Opcode opcode, InstFlags noWrap)
	{
		let select = other as Instruction;
		if ((select == null) || (select.mOpcode != .Select))
			return null;
		let condition = select.GetOperand(0);
		let ifTrue = select.GetOperand(1) as Constant, ifFalse = select.GetOperand(2) as Constant;
		if ((ifTrue == null) || (ifFalse == null) || !ValueTracking.IsGuaranteedNotToBeUndef(condition, mAssumptions))
			return null;
		let rangeTrue = range.IntersectWith(GetFromCondition(value, condition, true, false).Value.AsConstantRange(value.mType));
		let rangeFalse = range.IntersectWith(GetFromCondition(value, condition, false, false).Value.AsConstantRange(value.mType));
		let otherTrue = ifTrue.ToConstantRange(), otherFalse = ifFalse.ToConstantRange();
		if (isLeft)
			return Lattice.Range(Apply(opcode, noWrap, rangeTrue, otherTrue).UnionWith(Apply(opcode, noWrap, rangeFalse, otherFalse)));
		return Lattice.Range(Apply(opcode, noWrap, otherTrue, rangeTrue).UnionWith(Apply(opcode, noWrap, otherFalse, rangeFalse)));
	}

	Lattice? SolveBinary(Instruction inst, Opcode opcode, InstFlags noWrap, BasicBlock block)
	{
		let a = inst.GetOperand(0), b = inst.GetOperand(1);
		let rangeA = GetRange(a, inst, block);
		if (!rangeA.HasValue)
			return null;
		let threadedB = ThreadOverSelect(a, rangeA.Value, b, true, opcode, noWrap);
		if (threadedB.HasValue)
			return threadedB;
		let rangeB = GetRange(b, inst, block);
		if (!rangeB.HasValue)
			return null;
		let threadedA = ThreadOverSelect(b, rangeB.Value, a, false, opcode, noWrap);
		if (threadedA.HasValue)
			return threadedA;
		let merged = Lattice.Range(Apply(opcode, noWrap, rangeA.Value, rangeB.Value));
		if (!mPerPredRanges)
			return merged;
		if (!mBlocks.TryGetValue(block, let entry))
			return merged;
		if (!entry.mByPred.TryGetValue(a, let predsA))
			return merged;
		if (!entry.mByPred.TryGetValue(b, let predsB))
			return merged;
		let byPred = scope Dictionary<BasicBlock, Lattice>();
		Lattice overall = default;
		for (let pred in block.GetPredecessors(.. scope .()))
		{
			if (!predsA.TryGetValue(pred, let fromA))
				return merged;
			if (!predsB.TryGetValue(pred, let fromB))
				return merged;
			let result = Lattice.Range(Apply(opcode, noWrap, fromA.AsConstantRange(a.mType), fromB.AsConstantRange(b.mType)));
			if (result.IsOverdefined)
				return merged;
			byPred.TryAdd(pred, result);
			overall.MergeIn(result);
		}
		InsertPreds(inst, block, byPred);
		return merged.Intersect(overall);
	}

	Lattice? SolveIntrinsic(CallBase call, BasicBlock block)
	{
		let known = GetFromMetadata(call);
		if (!ConstantRange.IsIntrinsicSupported(call.IntrinsicID))
			return known;
		let ranges = scope List<ConstantRange>();
		for (int i < call.mNumArgs)
		{
			let range = GetRange(call.GetOperand(i), call, block);
			if (!range.HasValue)
				return null;
			ranges.Add(range.Value);
		}
		return Lattice.Range(ConstantRange.Intrinsic(call.IntrinsicID, ranges)).Intersect(known);
	}

	Lattice? SolveInsertElement(Instruction inst, BasicBlock block)
	{
		let element = GetBlockValue(inst.GetOperand(1), block, inst);
		if (!element.HasValue)
			return null;
		let vector = GetBlockValue(inst.GetOperand(0), block, inst);
		if (!vector.HasValue)
			return null;
		// Constants of different types cannot be merged.
		if (element.Value.IsConstant)
			return Lattice.Overdefined;
		var result = element.Value;
		result.MergeIn(vector.Value);
		return result;
	}

	Lattice? SolveExtractValue(Instruction inst, BasicBlock block)
	{
		let indices = ((ValueIndexInst)inst).mIndices;
		let overflow = InstCast.AsWithOverflowInst(inst.GetOperand(0));
		if ((overflow != null) && (indices.Count == 1) && (indices[0] == 0))
			return SolveBinary(overflow, overflow.IntrinsicBinaryOp, .None, block);
		let simple = InstructionSimplify.SimplifyExtractValueInst(inst.GetOperand(0), indices, SimpleQuery());
		return (simple != null) ? GetBlockValue(simple, block, inst) : Lattice.Overdefined;
	}

	// Edges

	Lattice? GetEdgeValue(Value value, BasicBlock from, BasicBlock to, Instruction context = null)
	{
		if (let constant = value as Constant)
			return Lattice.Get(constant);
		let local = GetEdgeValueLocal(value, from, to, true);
		if (!local.HasValue || local.Value.HasSingleValue)
			return local;
		let inBlock = GetBlockValue(value, from, from.Terminator);
		if (!inBlock.HasValue)
			return null;
		var known = inBlock.Value;
		// Assumptions in front of the use in the other block hold there, too.
		IntersectAssumptions(value, ref known, context);
		return local.Value.Intersect(known);
	}

	// Queries

	Lattice GetValueInBlock(Value value, BasicBlock block, Instruction context = null)
	{
		Debug.Assert(mStack.IsEmpty && mOnStack.IsEmpty);
		var result = GetBlockValue(value, block, context);
		if (!result.HasValue)
		{
			Solve();
			result = GetBlockValue(value, block, context);
		}
		return result.Value;
	}

	Lattice GetValueAt(Value value, Instruction context)
	{
		if (let constant = value as Constant)
			return .Get(constant);
		var result = (value is Instruction) ? GetFromMetadata((Instruction)value) : Lattice.Overdefined;
		IntersectAssumptions(value, ref result, context);
		return result;
	}

	Lattice GetValueOnEdge(Value value, BasicBlock from, BasicBlock to, Instruction context)
	{
		var result = GetEdgeValue(value, from, to, context);
		while (!result.HasValue)
		{
			Solve();
			result = GetEdgeValue(value, from, to, context);
		}
		return result.Value;
	}

	/// Also uses the conditions of a few selects and phi nodes that the value goes through.
	Lattice GetValueAtUse(Use* use)
	{
		let value = use.mValue;
		let user = (Instruction)use.mUser;
		var result = GetValueInBlock(value, user.mParent, user);
		var current = use;
		for (int i < 3)
		{
			Lattice? known = null;
			let inst = (Instruction)current.mUser;
			if (inst.mOpcode == .Select)
			{
				if (!ValueTracking.IsGuaranteedNotToBeUndef(inst.GetOperand(0), mAssumptions))
					break;
				if (current.OperandIndex != 0)
					known = GetFromCondition(value, inst.GetOperand(0), current.OperandIndex == 1, false);
			}
			else if (let phi = inst as PHINode)
				known = GetEdgeValueLocal(value, phi.GetIncomingBlock(current), phi.mParent, false);
			if (known.HasValue)
				result = result.Intersect(known.Value);
			if (!inst.HasOneUse || !ValueTracking.IsSafeToSpeculativelyExecute(inst, null, null, null, null, false, false))
				break;
			current = inst.mUseList;
		}
		return result;
	}

	static Constant GetSingle(Value value, Lattice lattice)
	{
		if (lattice.IsConstant)
			return lattice.ConstantValue;
		if (lattice.IsConstantRange())
		{
			let single = lattice.RangeValue.SingleElement;
			if (single.HasValue)
				return ConstantInt.Get(value.mType, single.Value);
		}
		return null;
	}

	/// Whether a pass asked for a value.
	bool mIsUsed;

	/// The value as a constant at the instruction context, or null.
	public Constant GetConstant(Value value, Instruction context)
	{
		mIsUsed = true;
		if (value.StripPointerCasts() is AllocaInst)
			return null;
		return GetSingle(value, GetValueInBlock(value, context.mParent, context));
	}

	public Constant GetConstantOnEdge(Value value, BasicBlock from, BasicBlock to, Instruction context = null)
	{
		mIsUsed = true;
		return GetSingle(value, GetValueOnEdge(value, from, to, context));
	}

	public ConstantRange GetConstantRange(Value value, Instruction context, bool undefAllowed)
	{
		mIsUsed = true;
		return GetValueInBlock(value, context.mParent, context).AsConstantRange(value.mType, undefAllowed);
	}

	public ConstantRange GetConstantRangeAtUse(Use* use, bool undefAllowed)
	{
		mIsUsed = true;
		return GetValueAtUse(use).AsConstantRange(use.mValue.mType, undefAllowed);
	}

	public ConstantRange GetConstantRangeOnEdge(Value value, BasicBlock from, BasicBlock to, Instruction context = null)
	{
		mIsUsed = true;
		return GetValueOnEdge(value, from, to, context).AsConstantRange(value.mType, true);
	}

	static Constant GetPredicateResult(CmpPredicate predicate, Constant constant, Lattice lattice, DataLayout layout)
	{
		if (lattice.IsConstant)
			return ConstantFolding.ConstantFoldCompareInstOperands(predicate, lattice.ConstantValue, constant, layout);
		let type = CmpInst.ResultType(constant.mType);
		if (lattice.IsConstantRange())
		{
			let other = constant.ToConstantRange();
			if (lattice.RangeValue.Icmp(predicate, other))
				return ConstantInt.True(type);
			if (lattice.RangeValue.Icmp(predicate.Inverse, other))
				return ConstantInt.False(type);
			return null;
		}
		if (!lattice.IsNotConstant || ((predicate != .IEQ) && (predicate != .INE)))
			return null;
		// The value differs from what is equal to the constant.
		let differs = ConstantFolding.ConstantFoldCompareInstOperands(.INE, lattice.ConstantValue, constant, layout);
		if ((differs == null) || !differs.IsNullValue)
			return null;
		return (predicate == .IEQ) ? ConstantInt.False(type) : ConstantInt.True(type);
	}

	/// The result of the comparison with a constant if it is known on the edge, or null.
	public Constant GetPredicateOnEdge(CmpPredicate predicate, Value value, Constant constant, BasicBlock from, BasicBlock to, Instruction context = null)
	{
		mIsUsed = true;
		return GetPredicateResult(predicate, constant, GetValueOnEdge(value, from, to, context), mLayout);
	}

	Constant GetPredicateWithConstantAt(CmpPredicate predicate, Value value, Constant constant, Instruction context, bool useBlockValue)
	{
		if (value.mType.IsPointer && constant.IsNullValue &&
			ValueTracking.IsKnownNonZero(value.StripPointerCastsSameRepresentation(), SimpleQuery()))
		{
			let type = CmpInst.ResultType(constant.mType);
			if (predicate == .IEQ)
				return ConstantInt.False(type);
			if (predicate == .INE)
				return ConstantInt.True(type);
		}
		let block = context.mParent;
		let result = GetPredicateResult(predicate, constant, useBlockValue ? GetValueInBlock(value, block, context) : GetValueAt(value, context), mLayout);
		if (result != null)
			return result;
		// The value may differ between predecessors while the result does not.
		let preds = block.GetPredecessors(.. scope .());
		if (preds.IsEmpty)
			return null;
		if ((let phi = value as PHINode) && (phi.mParent == block))
		{
			Constant common = null;
			for (int i < phi.NumIncoming)
			{
				let onEdge = GetPredicateOnEdge(predicate, phi.GetIncomingValue(i), constant, phi.GetIncomingBlock(i), block, context);
				if ((onEdge == null) || ((i > 0) && (onEdge != common)))
				{
					common = null;
					break;
				}
				common = onEdge;
			}
			if (common != null)
				return common;
		}
		if ((value is Instruction) && (((Instruction)value).mParent == block))
			return null;
		let first = GetPredicateOnEdge(predicate, value, constant, preds[0], block, context);
		if (first == null)
			return null;
		for (int i = 1; i < preds.Count; i++)
		{
			if (GetPredicateOnEdge(predicate, value, constant, preds[i], block, context) != first)
				return null;
		}
		return first;
	}

	/// The result of a comparison if it is known at an instruction. Without useBlockValue, only assumptions and the like in
	/// front of the instruction count.
	public Constant GetPredicateAt(CmpPredicate predicate, Value a, Value b, Instruction context, bool useBlockValue)
	{
		mIsUsed = true;
		if (let constant = b as Constant)
			return GetPredicateWithConstantAt(predicate, a, constant, context, useBlockValue);
		if (let constant = a as Constant)
			return GetPredicateWithConstantAt(predicate.Swapped, b, constant, context, useBlockValue);
		if (!useBlockValue)
			return null;
		let left = GetValueInBlock(a, context.mParent, context);
		if (left.IsOverdefined)
			return null;
		let right = GetValueInBlock(b, context.mParent, context);
		return left.GetCompare(predicate, CmpInst.ResultType(a.mType), right, mLayout);
	}
}
