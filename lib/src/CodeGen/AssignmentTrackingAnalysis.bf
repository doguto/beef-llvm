// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/AssignmentTrackingAnalysis.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// Says that a variable is at a location from some place on. The variable is a number of FunctionVarLocs.
struct VarLocInfo
{
	public int32 mVariable;
	public MDNode mExpression;
	public MDNode mDebugLoc;
	/// The raw location, as a debug record has it.
	public Metadata mValues;

	public bool HasArgList => mValues is DIArgList;

	public void GetValues(List<Value> values)
	{
		if (let list = mValues as DIArgList)
		{
			for (let arg in list.mArgs)
				values.Add(arg.Value);
		}
		else if (let value = mValues as ValueAsMetadata)
			values.Add(value.Value);
	}

	public bool IsKillLocation
	{
		get
		{
			if (mValues is MDNode)
				return true;
			let values = GetValues(.. scope .());
			for (let value in values)
			{
				if (value is UndefValue)
					return true;
			}
			return values.IsEmpty && !DIExpr.IsComplex(mExpression);
		}
	}
}

/// Where the variables of a function are, worked out from the links between stores and records about assignments.
class FunctionVarLocs
{
	List<DebugVariable> mVariables = new .() ~ delete _;
	Dictionary<DebugVariable, int32> mNumbers = new .() ~ delete _;
	/// Variables that are at one place in the whole function.
	public List<VarLocInfo> mSingleLocations = new .() ~ delete _;
	/// The definitions in front of instructions and debug records. Upstream calls such a group a wedge.
	Dictionary<Object, List<VarLocInfo>> mWedges = new .() ~ DeleteDictionaryAndValues!(_);

	public int VariableCount => mVariables.Count;
	public DebugVariable GetVariable(int32 number) => mVariables[number];

	public int32 InsertVariable(DebugVariable variable)
	{
		if (mNumbers.TryGetValue(variable, let known))
			return known;
		let number = (int32)mVariables.Count;
		mVariables.Add(variable);
		mNumbers.Add(variable, number);
		return number;
	}

	public List<VarLocInfo> GetWedge(Object before) => mWedges.TryGetValue(before, let wedge) ? wedge : null;

	/// Takes a copy.
	public void SetWedge(Object before, List<VarLocInfo> wedge)
	{
		if (mWedges.TryGetValue(before, let known))
		{
			known.Clear();
			known.AddRange(wedge);
		}
		else
			mWedges.Add(before, new List<VarLocInfo>(wedge));
	}

	public void AddVarLoc(Object before, VarLocInfo location)
	{
		if (!mWedges.TryGetValue(before, var wedge))
		{
			wedge = new .();
			mWedges.Add(before, wedge);
		}
		wedge.Add(location);
	}

	/// All definitions in front of an instruction, those in front of its debug records included.
	public void GetLocations(Instruction inst, List<VarLocInfo> locations)
	{
		let last = GetWedge(inst);
		// Upstream forgets those of the records if there is nothing for the instruction itself.
		if (last == null)
			return;
		if (inst.HasDbgRecords)
		{
			for (let record in inst.mDbgRecords)
			{
				if (record.IsLabel)
					continue;
				if (let wedge = GetWedge(record))
					locations.AddRange(wedge);
			}
		}
		locations.AddRange(last);
	}
}

static class AssignmentTrackingAnalysis
{
	/// The caller deletes the result, which is null when the module does not use assignment tracking.
	public static FunctionVarLocs Run(IRFunction func, bool coalesceFragments)
	{
		if (!DebugInfo.IsAssignmentTrackingEnabled(func.mModule))
			return null;
		let result = new FunctionVarLocs();
		// The analysis will generate location definitions for all variables, but we only need to perform a dataflow on the set of variables which have a
		// stack slot. Find those now.
		let withStackSlot = scope HashSet<DebugVariable>();
		let records = scope List<DbgRecord>();
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				records.Clear();
				DebugInfo.GetAssignMarkers(inst, records);
				for (let record in records)
					withStackSlot.Add(.(record, false));
			}
		}
		// Following coalesceFragments and the redundant definitions only matter if there are any locations.
		if (scope AssignmentTrackingLowering(func, result, withStackSlot).Run())
		{
			scope MemLocFragmentFill(func, result, withStackSlot, coalesceFragments).Run();
			// Remove redundant entries. As well as reducing memory consumption and avoiding waiting cycles later by burning some now, this has another
			// important job. That is to work around some SelectionDAG quirks. See RemoveRedundantDbgLocsUsingForwardScan comments for more info.
			for (let block in func.Blocks)
			{
				RemoveRedundantBackward(block, result);
				if (block == func.mFirst)
					RemoveUndefFromEntryBlock(block, result);
				RemoveRedundantForward(block, result);
			}
		}
		return result;
	}

	public static DebugVariable GetAggregate(DebugVariable variable) => .(variable.mVariable, null, variable.mInlinedAt);
	public static DIFragment FragmentOrDefault(DebugVariable variable) => variable.mFragment ?? DIFragment(uint64.MaxValue, 0);

	/// The instruction or debug record behind one of these.
	public static Object GetNextNode(Object position)
	{
		if (let record = position as DbgRecord)
		{
			let records = record.mInst.mDbgRecords;
			let index = records.IndexOf(record);
			return (index + 1 < records.Count) ? (Object)records[index + 1] : record.mInst;
		}
		let next = ((Instruction)position).mNext;
		return next.HasDbgRecords ? (Object)next.mDbgRecords[0] : next;
	}

	/// A definition is redundant if all bits of the variable that it is about are defined again before an instruction comes.
	static void RemoveRedundantBackward(BasicBlock block, FunctionVarLocs locations)
	{
		let definedBytes = scope Dictionary<DebugVariable, BitVector>();
		void Clear()
		{
			for (let bytes in definedBytes.Values)
				delete bytes;
			definedBytes.Clear();
		}
		void Handle(Object position)
		{
			let wedge = locations.GetWedge(position);
			if (wedge == null)
				return;
			let kept = scope List<VarLocInfo>();
			for (int i = wedge.Count - 1; i >= 0; i--)
			{
				let location = wedge[i];
				let aggregate = GetAggregate(locations.GetVariable(location.mVariable));
				let size = DebugInfo.GetVariableSize(aggregate.mVariable) ?? 0;
				let sizeInBytes = (size + 7) / 8;
				// Cutoff for large variables to prevent expensive bitvector operations.
				if ((sizeInBytes == 0) || (sizeInBytes > 2048))
				{
					// If the size is unknown (0) then keep this location def to be safe.
					kept.Add(location);
					continue;
				}
				// Only keep this location definition if it is not fully eclipsed by other definitions in this wedge that come after it.
				let isFirst = !definedBytes.TryGetValue(aggregate, var bytes);
				if (isFirst)
				{
					bytes = new .((.)sizeInBytes);
					definedBytes.Add(aggregate, bytes);
				}
				let fragment = DIExpr.GetFragment(location.mExpression) ?? DIFragment(size, 0);
				let isInvalid = fragment.mOffset + fragment.mSize > size;
				let start = (int)(fragment.mOffset / 8), end = (int)((fragment.mOffset + fragment.mSize + 7) / 8);
				bool isNew = isFirst || isInvalid;
				if (!isNew)
				{
					for (int j = start; j < end; j++)
						isNew |= !bytes[j];
				}
				if (!isNew)
					continue;
				if (!isInvalid)
				{
					for (int j = start; j < end; j++)
						bytes.Add(j);
				}
				kept.Add(location);
			}
			if (kept.Count != wedge.Count)
			{
				let inOrder = scope List<VarLocInfo>();
				for (int i = kept.Count - 1; i >= 0; i--)
					inOrder.Add(kept[i]);
				locations.SetWedge(position, inOrder);
			}
		}
		for (var inst = block.mLast; inst != null; inst = inst.mPrev)
		{
			// Only the definitions in front of the same instruction are adjacent.
			Clear();
			Handle(inst);
			if (!inst.HasDbgRecords)
				continue;
			for (int i = inst.mDbgRecords.Count - 1; i >= 0; i--)
			{
				if (!inst.mDbgRecords[i].IsLabel)
					Handle(inst.mDbgRecords[i]);
			}
		}
		Clear();
	}

	/// Drops definitions that repeat the one before. Upstream's instruction selection could put such ones at wrong places.
	static void RemoveRedundantForward(BasicBlock block, FunctionVarLocs locations)
	{
		let current = scope Dictionary<DebugVariable, (Metadata mValues, MDNode mExpression)>();
		FilterForward(block, locations, scope [&](location) =>
			{
				// Reference to the last location of the variable, whatever part of it that is about.
				let key = DebugVariable(locations.GetVariable(location.mVariable).mVariable, null, location.mDebugLoc.GetNode("inlinedAt"));
				let values = Resolve(location.mValues);
				if (current.TryGetValue(key, let known) && (known.mValues == values) && (known.mExpression == location.mExpression))
					return false;
				current[key] = (values, location.mExpression);
				return true;
			});
	}

	static Metadata Resolve(Metadata node) => (node is ValueAsMetadata) ? ((ValueAsMetadata)node).Resolve() : node;

	/// Without a definition a variable has no location at the start of the function anyway.
	static void RemoveUndefFromEntryBlock(BasicBlock block, FunctionVarLocs locations)
	{
		let defined = scope List<(DebugVariable mAggregate, DIFragment mFragment)>();
		FilterForward(block, locations, scope [&](location) =>
			{
				let variable = locations.GetVariable(location.mVariable);
				let aggregate = DebugVariable(variable.mVariable, null, location.mDebugLoc.GetNode("inlinedAt"));
				let fragment = FragmentOrDefault(variable);
				// Remove undef entries that are encountered before any non-undef intrinsics from the entry block.
				if (location.IsKillLocation)
				{
					bool isDefined = false;
					for (let entry in defined)
					{
						if ((entry.mAggregate == aggregate) && (entry.mFragment.mOffset < fragment.mOffset + fragment.mSize) &&
							(fragment.mOffset < entry.mFragment.mOffset + entry.mFragment.mSize))
							isDefined = true;
					}
					if (!isDefined)
						return false;
				}
				for (let entry in defined)
				{
					if ((entry.mAggregate == aggregate) && (entry.mFragment == fragment))
						return true;
				}
				defined.Add((aggregate, fragment));
				return true;
			});
	}

	static void FilterForward(BasicBlock block, FunctionVarLocs locations, delegate bool(in VarLocInfo location) keep)
	{
		void Handle(Object position)
		{
			let wedge = locations.GetWedge(position);
			if (wedge == null)
				return;
			let kept = scope List<VarLocInfo>();
			for (int i < wedge.Count)
			{
				let location = wedge[i];
				if (keep(location))
					kept.Add(location);
			}
			if (kept.Count != wedge.Count)
				locations.SetWedge(position, kept);
		}
		for (let inst in block.Instructions)
		{
			if (inst.HasDbgRecords)
			{
				for (let record in inst.mDbgRecords)
				{
					if (!record.IsLabel)
						Handle(record);
				}
			}
			Handle(inst);
		}
	}
}

/// Finds out for each variable with a stack slot whether the slot or the value of the last assignment is the better location.
class AssignmentTrackingLowering
{
	/// Upstream drops the debug information of larger functions.
	const int cMaxNumBlocks = 10000;

	/// Where the current value of a variable is: in the stack slot, or as a value that a record names, or nowhere.
	enum LocKind : uint8
	{
		case None, Mem, Val;
	}

	/// The assignment that memory or the debugger's view of a variable has. Without an ID there was none, or more than one is possible.
	struct Assignment
	{
		public MDNode mID;
		/// The record of the assignment if it is known.
		public DbgRecord mSource;

		public this(MDNode id, DbgRecord source)
		{
			mID = id;
			mSource = source;
		}
	}

	class BlockInfo
	{
		/// The variables with entries in the lists.
		public BitVector mTracked ~ delete _;
		public Assignment[] mStack ~ delete _;
		public Assignment[] mDebug ~ delete _;
		public LocKind[] mLive ~ delete _;

		public this(int count)
		{
			mTracked = new .(count);
			mStack = new .[count];
			mDebug = new .[count];
			mLive = new .[count];
		}

		public void Set(BlockInfo other)
		{
			mTracked.Set(other.mTracked);
			other.mStack.CopyTo(mStack);
			other.mDebug.CopyTo(mDebug);
			other.mLive.CopyTo(mLive);
		}

		public bool Equals(BlockInfo other)
		{
			if (!mTracked.HasSameBits(other.mTracked))
				return false;
			for (int i < mLive.Count)
			{
				if (mLive[i] != other.mLive[i])
					return false;
				if (mTracked[i] && ((mStack[i].mID != other.mStack[i].mID) || (mDebug[i].mID != other.mDebug[i].mID)))
					return false;
			}
			return true;
		}

		static Assignment Join(Assignment a, Assignment b)
		{
			if ((a.mID != b.mID) || (a.mID == null))
				return default;
			// The sources may differ in the source location.
			DbgRecord source = null;
			if ((a.mSource == b.mSource) || ((a.mSource != null) && (b.mSource != null) && IsEquivalent(a.mSource, b.mSource)))
				source = a.mSource;
			return .(a.mID, source);
		}

		static bool IsEquivalent(DbgRecord a, DbgRecord b)
		{
			if ((a.mKind != b.mKind) || (a.mArgs.Count != b.mArgs.Count))
				return false;
			for (int i < a.mArgs.Count - 1)
			{
				if (a.mArgs[i] != b.mArgs[i])
					return false;
			}
			return true;
		}

		/// Variables that only one of them tracks get no location.
		public void Join(BlockInfo other)
		{
			for (int i < mLive.Count)
			{
				if (mTracked[i] && other.mTracked[i])
				{
					if (mLive[i] != other.mLive[i])
						mLive[i] = .None;
					mStack[i] = Join(mStack[i], other.mStack[i]);
					mDebug[i] = Join(mDebug[i], other.mDebug[i]);
				}
				else
				{
					mLive[i] = .None;
					mStack[i] = default;
					mDebug[i] = default;
				}
			}
			mTracked.Add(other.mTracked);
		}
	}

	/// A store to an alloca, in bits.
	struct StoreInfo
	{
		public AllocaInst mBase;
		public uint64 mOffset;
		public uint64 mSize;
	}

	readonly IRFunction mFunc;
	readonly Context mContext;
	readonly DataLayout mLayout;
	readonly FunctionVarLocs mLocations;
	/// Variables here have no fragment.
	readonly HashSet<DebugVariable> mWithStackSlot;
	int mCount;
	/// The fragments of the same variable that lie in a fragment.
	Dictionary<int32, List<int32>> mContains = new .() ~ DeleteDictionaryAndValues!(_);
	/// Stores to variables that have no link to an assignment.
	Dictionary<Instruction, List<(int32 mVariable, StoreInfo mInfo)>> mUntaggedStores = new .() ~ DeleteDictionaryAndValues!(_);
	/// Variables that an instruction may change parts of.
	Dictionary<Instruction, List<int32>> mUnknownStores = new .() ~ DeleteDictionaryAndValues!(_);
	/// The new definitions in the order of the positions.
	List<Object> mInsertOrder = new .() ~ delete _;
	Dictionary<Object, List<VarLocInfo>> mInsertBefore = new .() ~ DeleteDictionaryAndValues!(_);
	Dictionary<BasicBlock, BlockInfo> mLiveIn = new .() ~ DeleteDictionaryAndValues!(_);
	Dictionary<BasicBlock, BlockInfo> mLiveOut = new .() ~ DeleteDictionaryAndValues!(_);
	/// Variables whose location kind changed between two instructions.
	HashSet<int32> mTouched = new .() ~ delete _;
	HashSet<DebugVariable> mNotAlwaysStackHomed = new .() ~ delete _;
	/// The state at the current place.
	BlockInfo mLive;

	public this(IRFunction func, FunctionVarLocs locations, HashSet<DebugVariable> withStackSlot)
	{
		mFunc = func;
		mContext = func.mModule.mContext;
		mLayout = func.mModule.mDataLayout;
		mLocations = locations;
		mWithStackSlot = withStackSlot;
	}

	int GetBlockCount()
	{
		int count = 0;
		for (let block in mFunc.Blocks)
			count++;
		return count;
	}

	static bool IsKillAddress(DbgRecord record)
	{
		let address = (record.Address as ValueAsMetadata)?.Value;
		return (address == null) || (address is UndefValue);
	}

	Metadata GetPoison() => mContext.GetValueMetadata(mContext.GetPoison(mContext.Int1Type));

	List<VarLocInfo> GetInsertList(Object before)
	{
		if (mInsertBefore.TryGetValue(before, let known))
			return known;
		let list = new List<VarLocInfo>();
		mInsertBefore.Add(before, list);
		mInsertOrder.Add(before);
		return list;
	}

	Span<int32> GetContained(int32 variable) => mContains.TryGetValue(variable, let list) ? (Span<int32>)list : .();

	void SetLocKind(int32 variable, LocKind kind)
	{
		void Set(int32 number)
		{
			mLive.mTracked.Add(number);
			mLive.mLive[number] = kind;
			mTouched.Add(number);
		}
		Set(variable);
		for (let part in GetContained(variable))
			Set(part);
	}

	void AddDef(Assignment[] assignments, int32 variable, Assignment assignment)
	{
		mLive.mTracked.Add(variable);
		assignments[variable] = assignment;
		// Use this assigment for all fragments contained within Var, but do not provide a Source because we cannot convert Var's value to a value for the
		// fragment.
		for (let part in GetContained(variable))
		{
			mLive.mTracked.Add(part);
			assignments[part] = .(assignment.mID, null);
		}
	}

	bool HasAssignment(Assignment[] assignments, int32 variable, MDNode id)
	{
		if (!mLive.mTracked[variable] || (assignments[variable].mID != id))
			return false;
		for (let part in GetContained(variable))
		{
			if (!mLive.mTracked[part] || (assignments[part].mID != id))
				return false;
		}
		return true;
	}

	/// The value that start points to, by an alloca that start is an offset from if possible.
	Value WalkToAllocaAndPrependOffsetDeref(Value start, ref MDNode expression)
	{
		var offset = APInt.Zero(mLayout.IndexBits(start.mType.AddressSpace));
		let end = start.StripAndAccumulateConstantOffsets(mLayout, ref offset, false);
		let ops = scope List<uint64>();
		if (!offset.IsZero)
		{
			ops.Add(DIExpr.cPlusUconst);
			ops.Add(offset.ZExtValue);
			expression = DIExpr.Prepend(expression, ops, false);
			ops.Clear();
		}
		ops.Add(DIExpr.cDeref);
		expression = DIExpr.Append(expression, ops);
		return end;
	}

	/// Makes a definition behind a position from a record.
	void EmitDbgValue(LocKind kind, DbgRecord source, Object after)
	{
		let insertList = GetInsertList(AssignmentTrackingAnalysis.GetNextNode(after));
		var location = VarLocInfo() { mVariable = mLocations.InsertVariable(.(source, true)), mDebugLoc = source.DebugLoc };
		if ((kind == .Mem) && !IsKillAddress(source))
		{
			var expression = source.AddressExpression;
			// Copy the fragment info over from the value-expression to the new DIExpression.
			if (let fragment = DIExpr.GetFragment(source.Expression))
				expression = DIExpr.CreateFragment(expression, fragment.mOffset, fragment.mSize);
			// The address-expression has an implicit deref, add it now.
			let address = WalkToAllocaAndPrependOffsetDeref(((ValueAsMetadata)source.Address).Value, ref expression);
			location.mValues = mContext.GetValueMetadata(address);
			location.mExpression = expression;
			insertList.Add(location);
			return;
		}
		// Without an address the value is the only choice.
		location.mValues = (kind == .None) ? GetPoison() : source.Location;
		location.mExpression = source.Expression;
		insertList.Add(location);
	}

	/// A definition behind an instruction that no record is about.
	void EmitUnsourced(Instruction after, int32 variable, MDNode expression, Metadata values)
	{
		let described = mLocations.GetVariable(variable);
		GetInsertList(AssignmentTrackingAnalysis.GetNextNode(after)).Add(.() { mVariable = variable, mExpression = expression, mValues = values,
			mDebugLoc = DebugInfo.GetLocation(mContext, 0, 0, described.mVariable.ScopeNode, described.mInlinedAt) });
	}

	MDNode EmptyExpression => DIExpr.Get(mContext, .());

	void ProcessInstruction(Instruction inst)
	{
		if (inst.GetMetadata((.)MDKind.DIAssignID) != null)
			ProcessTagged(inst);
		else if (mUntaggedStores.TryGetValue(inst, let stores))
		{
			// This instruction is an untagged store to variables: memory has the value.
			for (let (variable, info) in stores)
			{
				AddDef(mLive.mStack, variable, default);
				AddDef(mLive.mDebug, variable, default);
				SetLocKind(variable, .Mem);
				var expression = EmptyExpression;
				if (let fragment = mLocations.GetVariable(variable).mFragment)
					expression = DIExpr.CreateFragment(expression, fragment.mOffset, fragment.mSize);
				let ops = scope List<uint64>();
				if (info.mOffset != 0)
				{
					ops.Add(DIExpr.cPlusUconst);
					ops.Add(info.mOffset / 8);
				}
				ops.Add(DIExpr.cDeref);
				EmitUnsourced(inst, variable, DIExpr.Prepend(expression, ops, false), mContext.GetValueMetadata(info.mBase));
			}
		}
		else if (mUnknownStores.TryGetValue(inst, let variables))
		{
			for (let variable in variables)
				ProcessUnknownStore(inst, variable);
		}
	}

	void ProcessUnknownStore(Instruction inst, int32 variable)
	{
		// We may not have an entry in LocKind: it is None then.
		AddDef(mLive.mStack, variable, default);
		if (mLive.mLive[variable] != .Mem)
			return;
		// If the last assignment's value is known, use it.
		let assignment = mLive.mDebug[variable];
		if ((assignment.mID != null) && (assignment.mSource != null))
		{
			SetLocKind(variable, .Val);
			EmitDbgValue(.Val, assignment.mSource, inst);
			return;
		}
		// Otherwise the location of the variable is unknown from here on.
		EmitUnsourced(inst, variable, EmptyExpression, GetPoison());
	}

	void ProcessTagged(Instruction inst)
	{
		let id = inst.GetMetadata((.)MDKind.DIAssignID);
		for (let record in DebugInfo.GetAssignMarkers(inst, .. scope .()))
		{
			let variable = mLocations.InsertVariable(.(record, true));
			AddDef(mLive.mStack, variable, .(id, null));
			// The last assignment to the stack is linked to the last one of the debugger: the stack slot is right.
			if (HasAssignment(mLive.mDebug, variable, id))
			{
				SetLocKind(variable, .Mem);
				EmitDbgValue(.Mem, record, inst);
				// Upstream leaves the other records alone too.
				return;
			}
			// The memory now has an assignment that the debugger does not know yet, or no longer.
			let previous = mLive.mLive[variable];
			if (previous != .Mem)
			{
				SetLocKind(variable, previous);
				continue;
			}
			// The value in memory is stale from the debugger's point of view.
			let assignment = mLive.mDebug[variable];
			if (assignment.mID == null)
			{
				// We need to terminate any previously open location now.
				SetLocKind(variable, .None);
				EmitDbgValue(.None, record, inst);
				continue;
			}
			// The previous DebugValue Value can be used here.
			SetLocKind(variable, .Val);
			if (assignment.mSource != null)
				EmitDbgValue(.Val, assignment.mSource, inst);
			else
				// PrevAV.Source is nullptr so we must emit undef here.
				EmitDbgValue(.None, record, inst);
		}
	}

	void ProcessRecord(DbgRecord record)
	{
		// Ignore assignments to zero bits of the variable.
		let fragment = DIExpr.GetFragment(record.Expression);
		if (fragment.HasValue && (fragment.Value.mSize == 0))
			return;
		if (record.IsDeclare || !mWithStackSlot.Contains(.(record, false)))
			return;
		let variable = mLocations.InsertVariable(.(record, true));
		if (!record.IsAssign)
		{
			// We have no ID to create an Assignment with so we mark this assignment as NoneOrPhi. Note that the dbg.value still exists, we just cannot
			// determine the assignment responsible for setting this value.
			AddDef(mLive.mDebug, variable, default);
			SetLocKind(variable, .Val);
			EmitDbgValue(.Val, record, record);
			return;
		}
		AddDef(mLive.mDebug, variable, .(record.AssignID, record));
		// Check if the DebugValue and StackHomeValue both hold the same Assignment. If the address is not usable the value is the location, even though
		// the slot has it.
		let kind = (HasAssignment(mLive.mStack, variable, record.AssignID) && !IsKillAddress(record)) ? LocKind.Mem : LocKind.Val;
		SetLocKind(variable, kind);
		EmitDbgValue(kind, record, record);
	}

	void ResetInsertionPoint(Object after)
	{
		if (mInsertBefore.TryGetValue(AssignmentTrackingAnalysis.GetNextNode(after), let list))
			list.Clear();
	}

	void ProcessBlock(BasicBlock block)
	{
		// If the block starts with debug records, we need to process those first.
		bool isReady = !block.mFirst.HasDbgRecords;
		for (var inst = block.mFirst; inst != null;)
		{
			if (isReady)
			{
				if (inst.IsTerminator)
					break;
				ResetInsertionPoint(inst);
				ProcessInstruction(inst);
				inst = inst.mNext;
			}
			if ((inst != null) && inst.HasDbgRecords)
			{
				for (let record in inst.mDbgRecords)
				{
					if (record.IsLabel)
						continue;
					ResetInsertionPoint(record);
					ProcessRecord(record);
				}
			}
			isReady = true;
			// We've processed everything in the "frame". Now determine which variables cannot be represented by a dbg.declare.
			for (let variable in mTouched)
			{
				if (mLive.mLive[variable] != .Mem)
					mNotAlwaysStackHomed.Add(AssignmentTrackingAnalysis.GetAggregate(mLocations.GetVariable(variable)));
			}
			mTouched.Clear();
		}
	}

	/// Works out the state at the start of a block from the blocks in front of it that have one. Returns whether it changed.
	bool Join(BasicBlock block, HashSet<BasicBlock> visited)
	{
		let state = new BlockInfo(mCount);
		bool isFirst = true;
		for (let pred in block.GetPredecessors(.. scope .()))
		{
			if (!visited.Contains(pred))
				continue;
			if (isFirst)
				state.Set(mLiveOut[pred]);
			else
				state.Join(mLiveOut[pred]);
			isFirst = false;
		}
		if (!mLiveIn.TryGetValue(block, let known))
		{
			mLiveIn.Add(block, state);
			return true;
		}
		// Without visited predecessors the state stays, which is that of the entry block.
		let isSame = isFirst || known.Equals(state);
		if (!isSame)
			known.Set(state);
		delete state;
		return !isSame;
	}

	StoreInfo? GetStoreInfo(Value pointer, uint64 size)
	{
		var offset = APInt.Zero(mLayout.IndexBits(pointer.mType.AddressSpace));
		let alloca = pointer.StripAndAccumulateConstantOffsets(mLayout, ref offset, true) as AllocaInst;
		if ((alloca == null) || offset.IsNegative)
			return null;
		return StoreInfo() { mBase = alloca, mOffset = offset.ZExtValue * 8, mSize = size };
	}

	StoreInfo? GetUntaggedStore(Instruction inst)
	{
		if (let store = InstCast.AsStoreInst(inst))
		{
			let type = store.GetOperand(0).mType;
			return type.IsScalableVector ? null : GetStoreInfo(store.GetOperand(1), mLayout.SizeInBits(type));
		}
		if (let call = InstCast.AsMemIntrinsic(inst))
		{
			// We can't use a non-const size, bail.
			let length = call.GetOperand(2) as ConstantInt;
			return (length == null) ? null : GetStoreInfo(call.GetOperand(0), length.ZExtValue * 8);
		}
		return null;
	}

	/// The alloca that an intrinsic writes parts of.
	AllocaInst GetUnknownStore(Instruction inst)
	{
		let call = inst as CallBase;
		if (call == null)
			return null;
		switch (call.IntrinsicID)
		{
		case .ExperimentalVpStridedStore, .MaskedStore, .VpScatter, .MaskedScatter, .VpStore, .MaskedCompressstore:
			let address = call.GetOperand(1);
			var offset = APInt.Zero(mLayout.IndexBits(address.mType.AddressSpace));
			return address.StripAndAccumulateConstantOffsets(mLayout, ref offset, true) as AllocaInst;
		default: return null;
		}
	}

	/// Numbers the variables, finds which of their fragments contain which others, and stores without links.
	void CollectVariables()
	{
		let fragments = scope List<DebugVariable>();
		let seen = scope HashSet<DebugVariable>();
		let declares = scope List<DbgRecord>();
		void AddFragment(DebugVariable variable)
		{
			if (seen.Add(variable))
				fragments.Add(variable);
		}
		for (let block in mFunc.Blocks)
		{
			for (let inst in block.Instructions)
			{
				if (inst.HasDbgRecords)
				{
					for (let record in inst.mDbgRecords)
					{
						if (record.IsLabel)
							continue;
						if (record.IsDeclare)
							declares.Add(record);
						else if (mWithStackSlot.Contains(.(record, false)))
							AddFragment(.(record, true));
					}
				}
				if (let info = GetUntaggedStore(inst))
				{
					// Find markers linked to this alloca.
					for (let record in DebugInfo.GetAssignMarkers(info.mBase, .. scope .()))
					{
						if (IsKillAddress(record))
							continue;
						if (!DIExpr.ExtractLeadingOffset(record.AddressExpression, let addressOffset, scope .()))
							continue;
						let recordFragment = DIExpr.GetFragment(record.Expression);
						let described = recordFragment ?? DIFragment(DebugInfo.GetVariableSize(record.Variable) ?? 0, 0);
						if (!DIExpr.IntersectFragment(mLayout, info.mBase, info.mOffset, info.mSize, ((ValueAsMetadata)record.Address).Value, addressOffset * 8, 0,
							described, var fragment, ?))
							continue;
						if (fragment.HasValue && (fragment.Value.mSize == 0))
							continue;
						// FragInfo from the intersection is null if the store covers all of it.
						if (!fragment.HasValue)
							fragment = recordFragment;
						let aggregate = DebugVariable(record, false);
						if (!mWithStackSlot.Contains(aggregate))
							continue;
						let variable = DebugVariable(aggregate.mVariable, fragment, aggregate.mInlinedAt);
						// Cache this info for later.
						if (!mUntaggedStores.TryGetValue(inst, var stores))
						{
							stores = new .();
							mUntaggedStores.Add(inst, stores);
						}
						stores.Add((mLocations.InsertVariable(variable), info));
						AddFragment(variable);
					}
				}
				else if (let alloca = GetUnknownStore(inst))
				{
					for (let record in DebugInfo.GetAssignMarkers(alloca, .. scope .()))
					{
						// Because we can't currently represent the fragment info for this store, we treat it as an unusable store to the whole variable.
						let aggregate = DebugVariable(record, false);
						if (!mWithStackSlot.Contains(aggregate))
							continue;
						if (!mUnknownStores.TryGetValue(inst, var variables))
						{
							variables = new .();
							mUnknownStores.Add(inst, variables);
						}
						variables.Add(mLocations.InsertVariable(aggregate));
					}
				}
			}
		}
		let groups = scope Dictionary<DebugVariable, List<DebugVariable>>();
		for (let variable in fragments)
		{
			let aggregate = AssignmentTrackingAnalysis.GetAggregate(variable);
			if (!groups.TryGetValue(aggregate, var group))
			{
				group = scope:: .();
				groups.Add(aggregate, group);
			}
			group.Add(variable);
		}
		for (let group in groups.Values)
		{
			for (let inner in group)
			{
				let innerNumber = mLocations.InsertVariable(inner);
				let innerFragment = AssignmentTrackingAnalysis.FragmentOrDefault(inner);
				for (let outer in group)
				{
					if (outer == inner)
						continue;
					let outerFragment = AssignmentTrackingAnalysis.FragmentOrDefault(outer);
					if ((innerFragment.mOffset < outerFragment.mOffset) ||
						(innerFragment.mOffset + innerFragment.mSize > outerFragment.mOffset + outerFragment.mSize))
						continue;
					let outerNumber = mLocations.InsertVariable(outer);
					if (!mContains.TryGetValue(outerNumber, var contained))
					{
						contained = new .();
						mContains.Add(outerNumber, contained);
					}
					contained.Add(innerNumber);
				}
			}
		}
		// VariableIDs are 1-based upstream. The arrays of the blocks need no entries for variables that come later.
		mCount = mLocations.VariableCount;
		// Finally, insert the declares afterwards, so the first IDs are all partially stack homed vars.
		for (let record in declares)
			mLocations.mSingleLocations.Add(.() { mVariable = mLocations.InsertVariable(.(record, true)), mExpression = record.Expression, mDebugLoc = record.DebugLoc,
				mValues = record.Location });
	}

	/// Returns whether there are definitions other than single locations of declarations.
	public bool Run()
	{
		if (GetBlockCount() > cMaxNumBlocks)
			return false;
		// Note that this pass doesn't handle partially overlapping fragments (FIXME upstream).
		CollectVariables();
		RunDataflow();
		bool changed = false;
		// Insert the location definitions. The DebugAggregates that have only memory locations at offset zero become single locations.
		let alwaysStackHomed = scope HashSet<DebugVariable>();
		for (let position in mInsertOrder)
		{
			for (let entry in mInsertBefore[position])
			{
				var location = entry;
				let aggregate = AssignmentTrackingAnalysis.GetAggregate(mLocations.GetVariable(location.mVariable));
				// Skip this Var if it's not always stack homed.
				if (mNotAlwaysStackHomed.Contains(aggregate))
					continue;
				// Skip complex cases such as when different fragments of a variable have been split into different allocas. Skipping in this case means
				// falling back to using a list of defs (which could reduce coverage, but is no less correct).
				let elements = DIExpr.GetElements(location.mExpression, .. scope .());
				if ((elements.Count != 1) || (elements[0] != DIExpr.cDeref))
				{
					mNotAlwaysStackHomed.Add(aggregate);
					continue;
				}
				if (alwaysStackHomed.Add(aggregate))
				{
					location.mExpression = EmptyExpression;
					mLocations.mSingleLocations.Add(location);
					changed = true;
				}
			}
		}
		// Insert the other DEFs.
		for (let position in mInsertOrder)
		{
			let definitions = scope List<VarLocInfo>();
			for (let location in mInsertBefore[position])
			{
				// If this variable is always stack homed then we have already inserted a dbg.declare and deleted this dbg.value.
				if (alwaysStackHomed.Contains(AssignmentTrackingAnalysis.GetAggregate(mLocations.GetVariable(location.mVariable))))
					continue;
				definitions.Add(location);
				changed = true;
			}
			mLocations.SetWedge(position, definitions);
		}
		return EmitPromoted() || changed;
	}

	void RunDataflow()
	{
		// Prepare for traversal: blocks in reverse post-order, with the numbers that wait for this round and the next one.
		let order = GraphUtils.GetReversePostOrder(mFunc.mFirst, .. scope List<BasicBlock>());
		let numbers = scope Dictionary<BasicBlock, int>();
		let worklist = scope BitVector(order.Count);
		for (int i < order.Count)
			numbers.Add(order[i], i);
		worklist.AddAll();
		let pending = scope BitVector(order.Count);
		let visited = scope HashSet<BasicBlock>();
		mLive = scope BlockInfo(mCount);
		// Iterate over the blocks until the live-outs no longer change.
		while (!worklist.IsEmpty)
		{
			for (int number = worklist.First; number >= 0; number = worklist.Next(number + 1))
			{
				let block = order[number];
				bool changed = Join(block, visited);
				changed |= visited.Add(block);
				if (!changed)
					continue;
				mLive.Set(mLiveIn[block]);
				ProcessBlock(block);
				bool outChanged = false;
				if (!mLiveOut.TryGetValue(block, var liveOut))
				{
					liveOut = new BlockInfo(mCount);
					mLiveOut.Add(block, liveOut);
					// Upstream compares with an entry that has no variables at all.
					outChanged = mCount != 0;
				}
				outChanged |= !liveOut.Equals(mLive);
				if (outChanged)
				{
					liveOut.Set(mLive);
					for (let successor in block.GetSuccessors(.. scope .()))
						pending.Add(numbers[successor]);
				}
			}
			worklist.Set(pending);
			pending.Clear();
		}
		mLive = null;
	}

	/// Go through all of the variables that have been fully promoted and create location defs for them.
	bool EmitPromoted()
	{
		bool changed = false;
		for (let block in mFunc.Blocks)
		{
			for (let inst in block.Instructions)
			{
				if (!inst.HasDbgRecords)
					continue;
				for (let record in inst.mDbgRecords)
				{
					// Skip variables with a stack slot: they have been dealt with.
					if (record.IsLabel || record.IsDeclare || mWithStackSlot.Contains(.(record, false)))
						continue;
					mLocations.AddVarLoc(AssignmentTrackingAnalysis.GetNextNode(record), .() { mVariable = mLocations.InsertVariable(.(record, true)),
						mExpression = record.Expression, mDebugLoc = record.DebugLoc, mValues = record.Location });
					changed = true;
				}
			}
		}
		return changed;
	}
}

/// A definition of a part of a variable ends the definitions of larger parts for the consumers. If other bits of those are in memory still, this adds
/// definitions for them.
class MemLocFragmentFill
{
	/// Bits of a variable and the address that they are at, which is the number of an entry of mBases plus one, or 0 for none.
	struct Interval
	{
		public uint64 mStart;
		public uint64 mEnd;
		public int32 mBase;

		public this(uint64 start, uint64 end, int32 baseNumber)
		{
			mStart = start;
			mEnd = end;
			mBase = baseNumber;
		}
	}

	/// Intervals in order. Adjacent ones have different bases.
	class FragmentMap
	{
		public List<Interval> mIntervals = new .() ~ delete _;

		public void Set(FragmentMap other)
		{
			mIntervals.Clear();
			mIntervals.AddRange(other.mIntervals);
		}

		/// The first interval that ends behind the bit.
		public int Find(uint64 bit)
		{
			int index = 0;
			while ((index < mIntervals.Count) && (mIntervals[index].mEnd <= bit))
				index++;
			return index;
		}

		public bool Overlaps(uint64 start, uint64 end)
		{
			let index = Find(start);
			return (index < mIntervals.Count) && (mIntervals[index].mStart < end);
		}

		/// The bits are free.
		public void Insert(uint64 start, uint64 end, int32 baseNumber)
		{
			var added = Interval(start, end, baseNumber);
			var index = Find(start);
			if ((index > 0) && (mIntervals[index - 1].mEnd == start) && (mIntervals[index - 1].mBase == baseNumber))
			{
				added.mStart = mIntervals[--index].mStart;
				mIntervals.RemoveAt(index);
			}
			if ((index < mIntervals.Count) && (mIntervals[index].mStart == end) && (mIntervals[index].mBase == baseNumber))
			{
				added.mEnd = mIntervals[index].mEnd;
				mIntervals.RemoveAt(index);
			}
			mIntervals.Insert(index, added);
		}

		public bool Equals(FragmentMap other)
		{
			if (mIntervals.Count != other.mIntervals.Count)
				return false;
			for (int i < mIntervals.Count)
			{
				let a = mIntervals[i], b = other.mIntervals[i];
				if ((a.mStart != b.mStart) || (a.mEnd != b.mEnd) || (a.mBase != b.mBase))
					return false;
			}
			return true;
		}
	}

	/// The memory locations of the variables at some place.
	class VariableMap
	{
		public Dictionary<int32, FragmentMap> mFragments = new .() ~ DeleteDictionaryAndValues!(_);

		public void Set(VariableMap other)
		{
			for (let map in mFragments.Values)
				delete map;
			mFragments.Clear();
			for (let (variable, map) in other.mFragments)
				mFragments.Add(variable, new FragmentMap()..Set(map));
		}

		public bool Equals(VariableMap other)
		{
			if (mFragments.Count != other.mFragments.Count)
				return false;
			for (let (variable, map) in mFragments)
			{
				if (!other.mFragments.TryGetValue(variable, let otherMap) || !map.Equals(otherMap))
					return false;
			}
			return true;
		}
	}

	/// A new definition of bits in memory.
	struct FragMemLoc
	{
		public int32 mVariable;
		public int32 mBase;
		public uint64 mOffset;
		public uint64 mSize;
		public MDNode mDebugLoc;
	}

	readonly IRFunction mFunc;
	readonly FunctionVarLocs mLocations;
	readonly HashSet<DebugVariable> mWithStackSlot;
	readonly bool mCoalesceFragments;
	List<Metadata> mBases = new .() ~ delete _;
	List<DebugVariable> mAggregates = new .() ~ delete _;
	Dictionary<BasicBlock, VariableMap> mLiveIn = new .() ~ DeleteDictionaryAndValues!(_);
	Dictionary<BasicBlock, VariableMap> mLiveOut = new .() ~ DeleteDictionaryAndValues!(_);
	Dictionary<BasicBlock, List<(Object mBefore, FragMemLoc mLocation)>> mInsertions = new .() ~ DeleteDictionaryAndValues!(_);
	/// Of the block that is being processed.
	List<(Object mBefore, FragMemLoc mLocation)> mCurrent;

	public this(IRFunction func, FunctionVarLocs locations, HashSet<DebugVariable> withStackSlot, bool coalesceFragments)
	{
		mFunc = func;
		mLocations = locations;
		mWithStackSlot = withStackSlot;
		mCoalesceFragments = coalesceFragments;
	}

	static int32 GetIndex<T>(List<T> list, T item) where bool : operator T == T
	{
		for (int i < list.Count)
		{
			if (list[i] == item)
				return (.)i;
		}
		list.Add(item);
		return (.)list.Count - 1;
	}

	/// The bits that are at the same address in both.
	static void Meet(FragmentMap a, FragmentMap b)
	{
		let result = scope FragmentMap();
		for (let interval in a.mIntervals)
		{
			if (!b.Overlaps(interval.mStart, interval.mEnd) || (interval.mBase == 0))
				continue;
			for (int i = b.Find(interval.mStart); (i < b.mIntervals.Count) && (b.mIntervals[i].mStart < interval.mEnd); i++)
			{
				let other = b.mIntervals[i];
				if (other.mBase == interval.mBase)
					result.Insert(Math.Max(interval.mStart, other.mStart), Math.Min(interval.mEnd, other.mEnd), interval.mBase);
			}
		}
		a.Set(result);
	}

	static void Meet(VariableMap a, VariableMap b)
	{
		let missing = scope List<int32>();
		for (let (variable, map) in a.mFragments)
		{
			if (b.mFragments.TryGetValue(variable, let other))
				Meet(map, other);
			else
				missing.Add(variable);
		}
		for (let variable in missing)
			delete a.mFragments.GetAndRemove(variable).Value.value;
	}

	/// Works out what is in memory at the start of a block. Returns whether that changed.
	bool Meet(BasicBlock block, HashSet<BasicBlock> visited)
	{
		let state = new VariableMap();
		bool isFirst = true;
		for (let pred in block.GetPredecessors(.. scope .()))
		{
			// Ignore preds that haven't been processed yet. This is essentially the same as initialising all variables to implicit top value.
			if (!visited.Contains(pred))
				continue;
			if (isFirst)
				state.Set(mLiveOut[pred]);
			else
				Meet(state, mLiveOut[pred]);
			isFirst = false;
			// An empty set is the bottom.
			if (state.mFragments.IsEmpty)
				break;
		}
		if (!mLiveIn.TryGetValue(block, let known))
		{
			mLiveIn.Add(block, state);
			return true;
		}
		let isSame = known.Equals(state);
		if (!isSame)
			known.Set(state);
		delete state;
		return !isSame;
	}

	void InsertMemLoc(Object before, int32 variable, uint64 start, uint64 end, int32 baseNumber, MDNode debugLoc)
	{
		if (baseNumber != 0)
			mCurrent.Add((before, .() { mVariable = variable, mBase = baseNumber, mOffset = start, mSize = end - start, mDebugLoc = debugLoc }));
	}

	/// If the new bits joined others at the same base address, defines all of them again as one part, because consumers forget the others.
	void CoalesceFragments(Object before, int32 variable, uint64 start, uint64 end, int32 baseNumber, MDNode debugLoc, FragmentMap map)
	{
		if (!mCoalesceFragments)
			return;
		let coalesced = map.mIntervals[map.Find(start)];
		if ((coalesced.mStart != start) || (coalesced.mEnd != end))
			InsertMemLoc(before, variable, coalesced.mStart, coalesced.mEnd, baseNumber, debugLoc);
	}

	/// The byte offset of an expression that only adds one and reads memory, maybe for a fragment.
	static int64? GetDerefOffset(MDNode expression)
	{
		int64 offset = 0;
		let elements = DIExpr.GetElements(expression, .. scope .());
		int position = 0;
		if ((elements.Count > 2) && (elements[0] == DIExpr.cPlusUconst))
		{
			offset = (.)elements[1];
			position = 2;
		}
		else if ((elements.Count > 3) && (elements[0] == DIExpr.cConstu))
		{
			position = 3;
			if (elements[2] == DIExpr.cPlus)
				offset = (.)elements[1];
			else if (elements[2] == DIExpr.cMinus)
				offset = -(int64)elements[1];
			else
				return null;
		}
		if ((position >= elements.Count) || (elements[position] != DIExpr.cDeref))
			return null;
		if ((elements.Count == position + 1) || ((elements.Count == position + 4) && (elements[position + 1] == DIExpr.cFragment)))
			return offset;
		// Don't bother trying to interpret anything more complex.
		return null;
	}

	/// Updates the live set for a definition, and adds ones for the bits of older definitions that it hides.
	void AddDef(VarLocInfo location, Object before, VariableMap live)
	{
		let described = mLocations.GetVariable(location.mVariable);
		let size = DebugInfo.GetVariableSize(described.mVariable);
		if (!size.HasValue || !mWithStackSlot.Contains(AssignmentTrackingAnalysis.GetAggregate(described)))
			return;
		let debugLoc = location.mDebugLoc;
		let variable = GetIndex(mAggregates, DebugVariable(described.mVariable, null, debugLoc.GetNode("inlinedAt")));
		// [StartBit: EndBit) are the bits affected by this def.
		uint64 start = 0, end = size.Value;
		if (let fragment = DIExpr.GetFragment(location.mExpression))
		{
			start = fragment.mOffset;
			end = start + fragment.mSize;
		}
		// Insert a memory location if the variable's bits lie in memory as in the variable.
		let derefOffset = GetDerefOffset(location.mExpression);
		let baseNumber = (derefOffset.HasValue && ((uint64)(derefOffset.Value * 8) == start)) ? GetIndex(mBases, location.mValues) + 1 : (int32)0;
		if (!live.mFragments.TryGetValue(variable, var map))
		{
			// Add this variable to the BB map.
			map = new .();
			live.mFragments.Add(variable, map);
			map.Insert(start, end, baseNumber);
			return;
		}
		if (map.Overlaps(start, end))
		{
			let intervals = map.mIntervals;
			let first = map.Find(start), last = map.Find(end);
			let intersectsStart = intervals[first].mStart < start;
			let intersectsEnd = (last < intervals.Count) && (intervals[last].mStart < end);
			if (intersectsStart && intersectsEnd && (first == last))
			{
				// The new bits are inside of an interval, which is split.
				let outer = intervals[first];
				intervals[first].mEnd = start;
				InsertMemLoc(before, variable, outer.mStart, start, outer.mBase, debugLoc);
				map.Insert(end, outer.mEnd, outer.mBase);
				InsertMemLoc(before, variable, end, outer.mEnd, outer.mBase, debugLoc);
			}
			else
			{
				if (intersectsStart)
				{
					intervals[first].mEnd = start;
					InsertMemLoc(before, variable, intervals[first].mStart, start, intervals[first].mBase, debugLoc);
				}
				if (intersectsEnd)
				{
					intervals[last].mStart = end;
					InsertMemLoc(before, variable, end, intervals[last].mEnd, intervals[last].mBase, debugLoc);
				}
				for (int i = intervals.Count - 1; i >= 0; i--)
				{
					if ((intervals[i].mStart >= start) && (intervals[i].mEnd <= end))
						intervals.RemoveAt(i);
				}
			}
		}
		map.Insert(start, end, baseNumber);
		CoalesceFragments(before, variable, start, end, baseNumber, debugLoc, map);
	}

	void ProcessBlock(BasicBlock block, VariableMap live)
	{
		if (!mInsertions.TryGetValue(block, out mCurrent))
		{
			mCurrent = new .();
			mInsertions.Add(block, mCurrent);
		}
		mCurrent.Clear();
		void Handle(Object position)
		{
			let wedge = mLocations.GetWedge(position);
			if (wedge == null)
				return;
			for (let location in wedge)
				AddDef(location, position, live);
		}
		for (let inst in block.Instructions)
		{
			if (inst.HasDbgRecords)
			{
				for (let record in inst.mDbgRecords)
				{
					if (!record.IsLabel)
						Handle(record);
				}
			}
			Handle(inst);
		}
	}

	public void Run()
	{
		let order = GraphUtils.GetReversePostOrder(mFunc.mFirst, .. scope List<BasicBlock>());
		let numbers = scope Dictionary<BasicBlock, int>();
		let worklist = scope BitVector(order.Count);
		for (int i < order.Count)
			numbers.Add(order[i], i);
		worklist.AddAll();
		let pending = scope BitVector(order.Count);
		let visited = scope HashSet<BasicBlock>();
		while (!worklist.IsEmpty)
		{
			for (int number = worklist.First; number >= 0; number = worklist.Next(number + 1))
			{
				let block = order[number];
				bool changed = Meet(block, visited);
				changed |= visited.Add(block);
				if (!changed)
					continue;
				let live = scope VariableMap();
				live.Set(mLiveIn[block]);
				ProcessBlock(block, live);
				if (!mLiveOut.TryGetValue(block, var liveOut))
				{
					liveOut = new .();
					mLiveOut.Add(block, liveOut);
				}
				if (!liveOut.Equals(live))
				{
					liveOut.Set(live);
					for (let successor in block.GetSuccessors(.. scope .()))
						pending.Add(numbers[successor]);
				}
			}
			worklist.Set(pending);
			pending.Clear();
		}
		let context = mFunc.mModule.mContext;
		for (let insertions in mInsertions.Values)
		{
			for (let (before, added) in insertions)
			{
				let aggregate = mAggregates[added.mVariable];
				var expression = DIExpr.Get(context, .());
				if (added.mSize != DebugInfo.GetVariableSize(aggregate.mVariable).Value)
					expression = DIExpr.CreateFragment(expression, added.mOffset, added.mSize);
				let ops = scope List<uint64>();
				DIExpr.AppendOffset(ops, (.)(added.mOffset / 8));
				ops.Add(DIExpr.cDeref);
				expression = DIExpr.Prepend(expression, ops, false);
				mLocations.AddVarLoc(before, .() { mVariable = mLocations.InsertVariable(.(aggregate.mVariable, DIExpr.GetFragment(expression), added.mDebugLoc.GetNode("inlinedAt"))),
					mExpression = expression, mDebugLoc = added.mDebugLoc, mValues = mBases[added.mBase - 1] });
			}
		}
	}
}
