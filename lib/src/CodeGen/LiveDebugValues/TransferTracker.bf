// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/LiveDebugValues/InstrRefBasedImpl.cpp (TransferTracker)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen.LiveDebugValues;

/// Numbers for variables, or fragments of them.
class DebugVariableMap
{
	List<(DebugVariable variable, MDNode location)> mVariables = new .() ~ delete _;
	Dictionary<DebugVariable, int32> mIDs = new .() ~ delete _;

	public int32 Insert(DebugVariable variable, MDNode location)
	{
		if (mIDs.TryAdd(variable, let key, let id))
		{
			*id = (.)mVariables.Count;
			mVariables.Add((variable, location));
		}
		return *id;
	}

	/// Of a variable that has a number.
	public int32 GetID(DebugVariable variable) => mIDs[variable];
	public (DebugVariable variable, MDNode location) this[int32 id] => mVariables[id];
}

/// Follows where variables are inside of a block, when the values at its start are known, and makes a DBG_VALUE whenever a value moves or is lost.
class TransferTracker
{
	/// Where to insert DBG_VALUEs: after an instruction, or if the block is not null at its start.
	public class Transfer
	{
		public MachineInstr mPos;
		public MachineBasicBlock mBlock;
		public List<(int32 variable, MachineInstr inst)> mInsts = new .() ~ delete _;
	}

	/// Spill slots are better than callee-saved registers, and these than others: values stay there longer.
	public enum Quality : uint8
	{
		case Illegal, Register, CalleeSaved, SpillSlot;
	}

	public struct LocationAndQuality
	{
		public int32 mLoc = -1;
		public Quality mQuality = .Illegal;

		public this()
		{
		}

		public this(int loc, Quality quality)
		{
			mLoc = (.)loc;
			mQuality = quality;
		}
	}

	class ResolvedDbgValue
	{
		public List<ResolvedDbgOp> mOps = new .() ~ delete _;
		public DbgValueProperties mProperties;
	}

	class UseBeforeDef
	{
		public List<DbgOp> mValues = new .() ~ delete _;
		public int32 mVariable;
		public DbgValueProperties mProperties;
	}

	MLocTracker mMTracker;
	MachineFunction mFunc;
	TargetRegisterInfo mTRI;
	DebugVariableMap mVariables;
	BitVector mCalleeSaved;
	bool mEmitsEntryValues;

	/// What to insert, in order.
	public List<Transfer> mTransfers = new .() ~ DeleteContainerAndItems!(_);
	/// The value each location had when a variable was last put into it.
	List<ValueIDNum> mVarLocs = new .() ~ delete _;
	/// The variables in each location, null for none.
	List<HashSet<int32>> mActiveMLocs = new .() ~ DeleteContainerAndItems!(_);
	/// Where each variable is.
	Dictionary<int32, ResolvedDbgValue> mActiveVLocs = new .() ~ DeleteDictionaryAndValues!(_);
	/// DBG_VALUEs that have no place yet.
	public List<(int32 variable, MachineInstr inst)> mPending = new .() ~ delete _;
	/// Locations that refer to values which come later in the block, by the number of the instruction.
	Dictionary<int, List<UseBeforeDef>> mUseBeforeDefs = new .() ~ { for (let list in _.Values) DeleteContainerAndItems!(list); delete _; };
	/// Those of them which weren't overwritten meanwhile.
	HashSet<int32> mUseBeforeDefVariables = new .() ~ delete _;

	public this(MLocTracker tracker, DebugVariableMap variables, BitVector calleeSaved, bool emitsEntryValues)
	{
		mMTracker = tracker;
		mFunc = tracker.mFunc;
		mTRI = mFunc.mRegisterInfo;
		mVariables = variables;
		mCalleeSaved = calleeSaved;
		mEmitsEntryValues = emitsEntryValues;
	}

	HashSet<int32> Active(int loc)
	{
		while (mActiveMLocs.Count <= loc)
			mActiveMLocs.Add(null);
		if (mActiveMLocs[loc] == null)
			mActiveMLocs[loc] = new .();
		return mActiveMLocs[loc];
	}

	public bool HasActive(int loc) => (loc < mActiveMLocs.Count) && (mActiveMLocs[loc] != null) && !mActiveMLocs[loc].IsEmpty;

	void EraseActive(ResolvedDbgValue value, int32 variable, int except = -1)
	{
		for (let op in value.mOps)
		{
			if (!op.mIsConst && (op.mLoc != except))
				Active(op.mLoc).Remove(variable);
		}
	}

	void EraseVariable(int32 variable)
	{
		if (mActiveVLocs.GetAndRemove(variable) case .Ok(let entry))
			delete entry.value;
	}

	void SetVariable(int32 variable, Span<ResolvedDbgOp> ops, DbgValueProperties properties)
	{
		if (!mActiveVLocs.TryGetValue(variable, var value))
			mActiveVLocs.Add(variable, value = new .());
		value.mOps.Clear();
		value.mOps.AddRange(ops);
		value.mProperties = properties;
	}

	bool IsCalleeSaved(int loc)
	{
		let id = mMTracker.mLocToID[loc];
		if (id >= mMTracker.mNumRegs)
			return false;
		for (let alias_ in mTRI.Aliases((.)id))
		{
			if (mCalleeSaved[alias_])
				return true;
		}
		return false;
	}

	/// The quality of a location if it is more than a minimum.
	public Quality? GetQualityIfBetter(int loc, Quality min)
	{
		if (min >= .SpillSlot)
			return null;
		if (mMTracker.IsSpill(loc))
			return Quality.SpillSlot;
		if (min >= .CalleeSaved)
			return null;
		if (IsCalleeSaved(loc))
			return Quality.CalleeSaved;
		if (min >= .Register)
			return null;
		return Quality.Register;
	}

	/// Finds the best locations for values, among those that the locations have.
	void FindLocations(Dictionary<ValueIDNum, LocationAndQuality> wanted, delegate ValueIDNum(int loc) valueOf)
	{
		for (int i < mMTracker.NumLocs)
		{
			if (!wanted.TryGetRef(valueOf(i), let key, var previous))
				continue;
			if (let quality = GetQualityIfBetter(i, previous.mQuality))
				*previous = .(i, quality);
		}
	}

	void LoadVariable(MachineBasicBlock block, DbgOpIDMap ops, Dictionary<ValueIDNum, LocationAndQuality> locations, int32 variable, DbgValue value)
	{
		let values = scope List<DbgOp>();
		let resolved = scope List<ResolvedDbgOp>();
		// Loop over each value. If there's no location, recover it if we can, or wait for a definition later in the block.
		int lastUseBeforeDef = 0;
		bool isEntryValue = false;
		for (int i < value.mCount)
		{
			let id = value[i];
			let op = ops.Find(id);
			values.Add(op);
			if (id == DbgOpIDMap.cUndef)
				return;
			if (op.mIsConst)
			{
				resolved.Add(.(op.mOperand));
				continue;
			}
			// If the value has no location, we can't make a variable location.
			let place = locations[op.mID];
			if (place.mQuality == .Illegal)
			{
				// If it's a def that occurs in this block, register it as a use-before-def to be resolved as we step through the block.
				if ((op.mID.Block == block.mNumber) && !op.mID.IsPHI)
				{
					lastUseBeforeDef = Math.Max(lastUseBeforeDef, op.mID.Inst);
					continue;
				}
				RecoverAsEntryValue(variable, value.mProperties, op.mID);
				return;
			}
			// Defer modifying ActiveVLocs until after we've confirmed we have a live range.
			resolved.Add(.(place.mLoc));
			isEntryValue |= DIExpr.IsEntryValue(value.mProperties.mExpression);
		}
		// Add UseBeforeDef entry for the last value to be defined in this block.
		if (lastUseBeforeDef != 0)
		{
			AddUseBeforeDef(variable, value.mProperties, values, lastUseBeforeDef);
			return;
		}
		// The LiveIn value is available at block entry, begin tracking and record the transfer.
		let (debugVariable, location) = mVariables[variable];
		mPending.Add((variable, mMTracker.EmitLoc(resolved, debugVariable, location, value.mProperties)));
		// If the location is available at block entry and is an entry value, skip tracking and recording thr transfer.
		if (isEntryValue)
			return;
		for (let op in resolved)
		{
			if (!op.mIsConst)
				Active(op.mLoc).Add(variable);
		}
		SetVariable(variable, resolved, value.mProperties);
	}

	/// Starts a block, for which the values in machine locations and those of variables are known.
	public void LoadInlocs(MachineBasicBlock block, DbgOpIDMap ops, List<(int32 variable, DbgValue value)> variables)
	{
		for (let set in mActiveMLocs)
			set?.Clear();
		for (let value in mActiveVLocs.Values)
			delete value;
		mActiveVLocs.Clear();
		mVarLocs.Clear();
		for (let list in mUseBeforeDefs.Values)
			DeleteContainerAndItems!(list);
		mUseBeforeDefs.Clear();
		mUseBeforeDefVariables.Clear();

		let wanted = scope Dictionary<ValueIDNum, LocationAndQuality>();
		for (let entry in ref variables)
		{
			let value = &entry.value;
			if (value.mKind != .Def)
				continue;
			for (int i < value.mCount)
			{
				if (!DbgOpIDMap.IsConst((*value)[i]))
					wanted.TryAdd(ops.Find((*value)[i]).mID, .());
			}
		}
		// Upstream leaves the empty values out of mVarLocs, which has no effect because the tables have none of them by now.
		for (int i < mMTracker.NumLocs)
			mVarLocs.Add(mMTracker.mValues[i]);
		wanted.Remove(.cEmpty);
		FindLocations(wanted, scope (i) => mMTracker.mValues[i]);
		// Now map variables to their picked LocIdxes.
		for (let entry in ref variables)
			LoadVariable(block, ops, wanted, entry.variable, entry.value);
		FlushAtStart(block);
	}

	/// Remembers that a variable has a value that a later instruction of the block defines.
	public void AddUseBeforeDef(int32 variable, DbgValueProperties properties, List<DbgOp> values, int inst)
	{
		if (!mUseBeforeDefs.TryGetValue(inst, var list))
			mUseBeforeDefs.Add(inst, list = new .());
		let use = new UseBeforeDef() { mVariable = variable, mProperties = properties };
		use.mValues.AddRange(values);
		list.Add(use);
		mUseBeforeDefVariables.Add(variable);
	}

	/// After each instruction: finds locations for variables that waited for it.
	public void CheckInstForNewValues(int number, MachineInstr inst)
	{
		if (!mUseBeforeDefs.TryGetValue(number, let uses))
			return;
		// Map of values to the locations that store them for every value used by the variables that may have become available.
		let wanted = scope Dictionary<ValueIDNum, LocationAndQuality>();
		for (let use in uses)
		{
			if (!mUseBeforeDefVariables.Contains(use.mVariable))
				continue;
			for (let op in ref use.mValues)
			{
				if (!op.mIsConst)
					wanted.TryAdd(op.mID, .());
			}
		}
		// Exit early if we have no DbgValues to produce.
		if (wanted.IsEmpty)
			return;
		FindLocations(wanted, scope (i) => mMTracker.mValues[i]);
		// Using the map of values to locations, produce a final set of values for this variable.
		for (let use in uses)
		{
			if (!mUseBeforeDefVariables.Contains(use.mVariable))
				continue;
			let resolved = scope List<ResolvedDbgOp>();
			for (let op in ref use.mValues)
			{
				if (op.mIsConst)
				{
					resolved.Add(.(op.mOperand));
					continue;
				}
				let place = wanted[op.mID];
				if (place.mQuality == .Illegal)
					break;
				resolved.Add(.(place.mLoc));
			}
			// If at least one value used by this debug value is no longer available, i.e. one of the values was killed before we finished defining all of the
			// values used by this variable, discard.
			if (resolved.Count != use.mValues.Count)
				continue;
			let (debugVariable, location) = mVariables[use.mVariable];
			mPending.Add((use.mVariable, mMTracker.EmitLoc(resolved, debugVariable, location, use.mProperties)));
		}
		Flush(inst);
	}

	void AddTransfer(MachineInstr pos, MachineBasicBlock block)
	{
		if (mPending.IsEmpty)
			return;
		let transfer = new Transfer() { mPos = pos, mBlock = block };
		transfer.mInsts.AddRange(mPending);
		mTransfers.Add(transfer);
		mPending.Clear();
	}

	void FlushAtStart(MachineBasicBlock block) => AddTransfer(block.mFirst, block);
	/// Puts the pending DBG_VALUEs after an instruction.
	public void Flush(MachineInstr inst) => AddTransfer(inst.BundleStart, null);

	/// Whether the variable may be described by the value that a parameter had on entry.
	static bool IsEntryValueVariable(DebugVariable variable, MDNode expression) =>
		variable.mVariable.IsParameter && (variable.mInlinedAt == null) && (DIExpr.IsEmpty(expression) || DIExpr.IsDeref(expression));

	bool IsEntryValueValue(ValueIDNum value)
	{
		// Must be in entry block (block number zero), and be a PHI / live-in value.
		if ((value.Block != 0) || !value.IsPHI)
			return false;
		// Entry values must enter in a register.
		if (mMTracker.IsSpill(value.Loc))
			return false;
		let register = mMTracker.RegisterOf(value.Loc);
		return (register != mFunc.mFrameLowering.InitialCFARegister) && (register != mTRI.GetFrameRegister(mFunc));
	}

	/// If a value is lost, describes the variable by the value of a parameter on entry, if it is that.
	bool RecoverAsEntryValue(int32 variable, DbgValueProperties properties, ValueIDNum value)
	{
		// Is this variable location a candidate to be an entry value. First, should we be trying this at all?
		if (!mEmitsEntryValues)
			return false;
		var expression = properties.mExpression;
		// We don't currently emit entry values for DBG_VALUE_LISTs.
		if (properties.mIsVariadic)
		{
			// If this debug value can be converted to be non-variadic, then do so; otherwise give up.
			expression = DIExpr.ConvertToNonVariadic(expression);
			if (expression == null)
				return false;
		}
		let (debugVariable, location) = mVariables[variable];
		// If the variable has an entry value expression already, just use it.
		if (!DIExpr.IsEntryValue(expression))
		{
			// Is the variable appropriate for entry values (i.e., is a parameter). Is the value assigned to this variable still the entry value?
			if (!IsEntryValueVariable(debugVariable, expression) || !IsEntryValueValue(value))
				return false;
			expression = DIExpr.PrependEntryValue(expression);
		}
		let line = DebugInfo.GetLocation(debugVariable.mVariable.mContext, 0, 0, debugVariable.mVariable.ScopeNode, debugVariable.mInlinedAt);
		mPending.Add((variable, mFunc.CreateDebugValue(line, properties.mIsIndirect, .Use(mMTracker.RegisterOf(value.Loc)), debugVariable.mVariable, expression)));
		return true;
	}

	/// Changes a variable for a DBG_VALUE.
	public void RedefVar(MachineInstr inst)
	{
		DbgValueProperties properties = .(inst);
		let (first, end) = inst.DebugOperandRange;
		bool hasRegister = false;
		let ops = scope List<ResolvedDbgOp>();
		for (int i = first; i < end; i++)
		{
			if (!inst[i].IsReg)
				ops.Add(.(inst[i]));
			else
			{
				hasRegister = true;
				if (inst[i].Reg.IsValid)
					ops.Add(.(mMTracker.GetRegLoc(inst[i].Reg.Physical)));
			}
		}
		// Ignore non-register locations, we don't transfer those.
		if (inst.IsUndefDebugValue || DIExpr.IsEntryValue(properties.mExpression) || !hasRegister)
			ops.Clear();
		RedefVar(inst, properties, ops);
	}

	/// Changes a variable for a debug instruction whose locations were found. There are none for undefined and constant values.
	public void RedefVar(MachineInstr inst, DbgValueProperties properties, List<ResolvedDbgOp> locations)
	{
		let variable = mVariables.GetID(inst.DescribedVariable);
		// Any use-before-defs no longer apply.
		mUseBeforeDefVariables.Remove(variable);
		// Erase any previous location.
		if (mActiveVLocs.TryGetValue(variable, let previous))
			EraseActive(previous, variable);
		// If there _is_ no new location, all we had to do was erase.
		if (locations.IsEmpty)
		{
			EraseVariable(variable);
			return;
		}
		for (let op in locations)
		{
			if (op.mIsConst)
				continue;
			let loc = op.mLoc;
			// Check whether our local copy of values-by-location in #VarLocs is out of date. Wipe old tracking data for the location if it's been clobbered in the
			// meantime.
			if (mMTracker.mValues[loc] != mVarLocs[loc])
			{
				for (let lost in scope List<int32>(Active(loc).GetEnumerator()))
				{
					// If the variable has been lost, remove it from the other locations that it used.
					if (mActiveVLocs.TryGetValue(lost, let value))
						EraseActive(value, lost, loc);
					EraseVariable(lost);
				}
				Active(loc).Clear();
				mVarLocs[loc] = mMTracker.mValues[loc];
			}
			Active(loc).Add(variable);
		}
		SetVariable(variable, locations, properties);
	}

	/// The value in a location was overwritten, or if isUndef is false maybe not all of it.
	public void ClobberMloc(int loc, MachineInstr pos, bool makeUndef = true)
	{
		if ((loc < mActiveMLocs.Count) && (mActiveMLocs[loc] != null))
			ClobberMloc(loc, mVarLocs[loc], pos, makeUndef);
	}

	/// Tries to find another place for the variables that were in a location.
	public void ClobberMloc(int loc, ValueIDNum oldValue, MachineInstr pos, bool makeUndef = true)
	{
		if (!HasActive(loc))
			return;
		mVarLocs[loc] = .cEmpty;
		// Examine the remaining variable locations: if we can find the same value again, we can recover the location.
		int newLoc = -1;
		for (int i < mMTracker.NumLocs)
		{
			if (mMTracker.mValues[i] == oldValue)
				newLoc = i;
		}
		let variables = scope List<int32>(Active(loc).GetEnumerator());
		// If there is no location, and we weren't asked to make the variable explicitly undef, then stop here.
		if ((newLoc < 0) && !makeUndef)
		{
			// Try and recover a few more locations with entry values.
			for (let variable in variables)
				RecoverAsEntryValue(variable, mActiveVLocs[variable].mProperties, oldValue);
			Flush(pos);
			return;
		}
		// Examine all the variables based on this location.
		for (let variable in variables)
		{
			let value = mActiveVLocs[variable];
			let (debugVariable, location) = mVariables[variable];
			// Re-state the variable location: if there's no replacement then NewLoc is None and a $noreg DBG_VALUE will be created. Otherwise, a DBG_VALUE
			// identifying the alternative location will be emitted.
			if (newLoc < 0)
			{
				mPending.Add((variable, mMTracker.EmitLoc(default, debugVariable, location, value.mProperties)));
				EraseActive(value, variable, loc);
				EraseVariable(variable);
				continue;
			}
			ReplaceLoc(value, loc, newLoc);
			mPending.Add((variable, mMTracker.EmitLoc(value.mOps, debugVariable, location, value.mProperties)));
		}
		// We lazily track what locations have which values; if we've found a new location for the clobbered value, remember it.
		if (newLoc >= 0)
			mVarLocs[newLoc] = oldValue;
		Flush(pos);
		// Commit ActiveMLoc changes.
		Active(loc).Clear();
		if (newLoc >= 0)
		{
			for (let variable in variables)
				Active(newLoc).Add(variable);
		}
	}

	static void ReplaceLoc(ResolvedDbgValue value, int from, int to)
	{
		for (var op in ref value.mOps)
		{
			if (!op.mIsConst && (op.mLoc == from))
				op.mLoc = (.)to;
		}
	}

	/// Moves the variables from one location to another one, to which its value was copied.
	public void TransferMlocs(int source, int dest, MachineInstr pos)
	{
		// Does Src still contain the value num we expect? If not, it's been clobbered in the meantime, and our variable locations are stale.
		if (mVarLocs[source] != mMTracker.mValues[source])
			return;
		let moving = scope List<int32>(Active(source).GetEnumerator());
		mVarLocs[dest] = mVarLocs[source];
		for (let variable in moving)
		{
			Active(dest).Add(variable);
			// For each variable based on Src; create a location at Dst.
			let value = mActiveVLocs[variable];
			ReplaceLoc(value, source, dest);
			let (debugVariable, location) = mVariables[variable];
			mPending.Add((variable, mMTracker.EmitLoc(value.mOps, debugVariable, location, value.mProperties)));
		}
		Active(source).Clear();
		Flush(pos);
	}
}
