// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/LiveDebugValues/VarLocBasedImpl.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen.LiveDebugValues;

/// A place of a value: a register, a spill slot, or a constant.
struct VarLocPlace
{
	public enum Kind : uint8
	{
		case Register, Spill, Immediate;
	}

	public Kind mKind;
	/// The register, or the base of the address of the slot.
	public MCRegister mRegister;
	/// The offset of the slot, or the integer.
	public int64 mValue;
	/// The number or value of the IR that the constant is.
	public Object mConstant;

	public static bool operator==(Self a, Self b) => (a.mKind == b.mKind) && (a.mRegister == b.mRegister) && (a.mValue == b.mValue) && (a.mConstant === b.mConstant);

	public static Self OfRegister(MCRegister register) => .() { mKind = .Register, mRegister = register };
	public static Self OfSpill(MCRegister base_, int64 offset) => .() { mKind = .Spill, mRegister = base_, mValue = offset };

	public static Self OfOperand(MachineOperand operand)
	{
		if (operand.IsReg)
			return OfRegister(operand.Reg.IsValid ? operand.Reg.Physical : 0);
		if (operand.IsImm)
			return .() { mKind = .Immediate, mValue = operand.Imm };
		if (operand.IsFPImm)
			return .() { mKind = .Immediate, mConstant = operand.FPImm };
		if (operand.IsCImm)
			return .() { mKind = .Immediate, mConstant = operand.CImm };
		CodeGenError.Fatal("a debug value has an operand that is neither a register nor a constant");
	}
}

/// Where a variable is.
class VarLoc
{
	/// Parameters can be described by the value that a register had when the function was called.
	public enum EntryValueKind : uint8
	{
		/// No entry value.
		case None;
		/// The location is the entry value.
		case Value;
		/// The entry value is still valid, but the variable has a primary location too.
		case Backup;
		/// The same with a copy of the entry value in another register.
		case CopyBackup;
	}

	public DebugVariable mVariable;
	public MDNode mExpression;
	/// The debug value that the variable got the location from, maybe several transfers ago.
	public MachineInstr mInst;
	public EntryValueKind mEntryKind;
	public List<VarLocPlace> mPlaces = new .() ~ delete _;
	/// Which debug operands of the instruction the places come from.
	public List<int32> mOriginal = new .() ~ delete _;

	public this(MachineInstr inst)
	{
		mVariable = inst.DescribedVariable;
		mExpression = (MDNode)inst.DebugExpression.Metadata;
		mInst = inst;
		let (first, end) = inst.DebugOperandRange;
		for (int i = first; i < end; i++)
		{
			let place = VarLocPlace.OfOperand(inst[i]);
			int known = 0;
			while ((known < mPlaces.Count) && (mPlaces[known] != place))
				known++;
			if (known == mPlaces.Count)
			{
				mPlaces.Add(place);
				mOriginal.Add((.)(i - first));
			}
			else
			{
				// ReplaceArg removes one of the arguments, which gives those behind it other numbers.
				mExpression = DIExpr.ReplaceArg(mExpression, (.)mPlaces.Count, (.)known);
			}
		}
	}

	public this(VarLoc other)
	{
		mVariable = other.mVariable;
		mExpression = other.mExpression;
		mInst = other.mInst;
		mEntryKind = other.mEntryKind;
		mPlaces.AddRange(other.mPlaces);
		mOriginal.AddRange(other.mOriginal);
	}

	/// An entry value for a debug value with a register, or a backup of one.
	public this(MachineInstr inst, EntryValueKind kind, MDNode expression, MCRegister register) : this(inst)
	{
		mEntryKind = kind;
		mExpression = expression;
		mPlaces[0].mRegister = register;
	}

	/// A copy with another place in place of one.
	public VarLoc With(VarLocPlace old, VarLocPlace place)
	{
		let result = new VarLoc(this);
		result.mPlaces[mPlaces.IndexOf(old)] = place;
		return result;
	}

	public bool IsBackup => (mEntryKind == .Backup) || (mEntryKind == .CopyBackup);
	public bool Uses(VarLocPlace place) => mPlaces.Contains(place);
	public bool UsesRegister(MCRegister register) => Uses(.OfRegister(register));

	public MachineInstr BuildDebugValue(MachineFunction func)
	{
		var isIndirect = mInst.IsIndirectDebugValue;
		var expression = mExpression;
		let operands = scope List<MachineOperand>();
		let firstOperand = mInst.DebugOperandRange.first;
		for (int i < mPlaces.Count)
		{
			let place = mPlaces[i];
			let original = mInst[firstOperand + mOriginal[i]];
			switch (place.mKind)
			{
			case .Register:
				// An entry value refers to the register at the start of the function.
				operands.Add((mEntryKind == .Value) ? .Use(original.Reg) : .Use((Register)place.mRegister));
			case .Spill:
				let ops = scope List<uint64>();
				DIExpr.AppendOffset(ops, place.mValue);
				if (mInst.IsNonListDebugValue)
				{
					// Spills are indirect DBG_VALUEs, with a base register and offset. Use the original DBG_VALUEs expression to build the spilt location on top of.
					if (isIndirect)
						ops.Add(DIExpr.cDeref);
					expression = DIExpr.Prepend(expression, ops, false);
					isIndirect = true;
				}
				else
				{
					ops.Add(DIExpr.cDeref);
					expression = DIExpr.AppendOpsToArg(expression, ops, (.)i, false);
				}
				operands.Add(.Use((Register)place.mRegister));
			case .Immediate:
				operands.Add(original);
			}
		}
		if (mInst.IsNonListDebugValue)
			return func.CreateDebugValue(mInst.mDebugLoc, isIndirect, operands[0], mVariable.mVariable, expression);
		let inst = func.CreateInstr(TargetOpcode.DBG_VALUE_LIST, mInst.mDebugLoc);
		inst.Add(.Metadata(mVariable.mVariable));
		inst.Add(.Metadata(expression));
		for (let operand in operands)
			inst.Add(operand);
		return inst;
	}
}

/// All locations that came up, with numbers in the order in which they did.
class VarLocMap
{
	/// Compares what the locations are, not what they were made from.
	struct Key : IHashable
	{
		public VarLoc mLocation;

		public this(VarLoc location)
		{
			mLocation = location;
		}

		public int GetHashCode()
		{
			var result = mLocation.mVariable.GetHashCode() &* 31 &+ (int)mLocation.mExpression.mId;
			for (let place in mLocation.mPlaces)
				result = result &* 31 &+ (int)place.mRegister &+ (int)place.mValue;
			return result;
		}

		public static bool operator==(Self a, Self b)
		{
			let first = a.mLocation, second = b.mLocation;
			if ((first.mEntryKind != second.mEntryKind) || (first.mVariable != second.mVariable) || (first.mExpression != second.mExpression) ||
				(first.mPlaces.Count != second.mPlaces.Count))
				return false;
			for (int i < first.mPlaces.Count)
			{
				if (first.mPlaces[i] != second.mPlaces[i])
					return false;
			}
			return true;
		}
	}

	List<VarLoc> mLocations = new .() ~ DeleteContainerAndItems!(_);
	Dictionary<Key, int32> mNumbers = new .() ~ delete _;
	/// The numbers of the locations that use a register, without entry values.
	public Dictionary<MCRegister, List<int32>> mByRegister = new .() ~ DeleteDictionaryAndValues!(_);
	/// The numbers of those in spill slots.
	public List<int32> mSpills = new .() ~ delete _;
	/// The numbers of the backups of entry values.
	public List<int32> mBackups = new .() ~ delete _;

	public VarLoc this[int32 number] => mLocations[number];

	/// Takes over the location, or deletes it if there is an equal one.
	public int32 Insert(VarLoc location)
	{
		if (mNumbers.TryGetValue(.(location), let known))
		{
			delete location;
			return known;
		}
		let number = (int32)mLocations.Count;
		mLocations.Add(location);
		mNumbers.Add(.(location), number);
		if (location.IsBackup)
			mBackups.Add(number);
		if (location.mEntryKind != .None)
			return number;
		bool isSpilled = false;
		for (let place in location.mPlaces)
		{
			isSpilled |= place.mKind == .Spill;
			if ((place.mKind != .Register) || (place.mRegister == 0))
				continue;
			if (!mByRegister.TryGetValue(place.mRegister, var list))
				mByRegister.Add(place.mRegister, list = new .());
			if (list.IsEmpty || (list.Back != number))
				list.Add(number);
		}
		if (isSpilled)
			mSpills.Add(number);
		return number;
	}
}

/// Carries debug values on to the blocks behind them, and to the places where the registers are copied, spilled and restored to. For functions whose
/// debug instructions refer to registers and not to instructions.
class VarLocBasedLDV
{
	struct FragmentKey : IHashable
	{
		public MDNode mVariable;
		public DIFragment mFragment;

		public this(MDNode variable, DIFragment fragment)
		{
			mVariable = variable;
			mFragment = fragment;
		}

		public int GetHashCode() => (int)mVariable.mId &* 31 &+ mFragment.GetHashCode();
		public static bool operator==(Self a, Self b) => (a.mVariable == b.mVariable) && (a.mFragment == b.mFragment);
	}

	/// Stands for the whole variable.
	static readonly DIFragment cWhole = .(uint32.MaxValue, 0);

	enum TransferKind
	{
		case Copy, Spill, Restore;
	}

	MachineFunction mFunc;
	TargetRegisterInfo mTRI;
	TargetInstrInfo mTII;
	MCRegister mStackPointer;
	bool mEmitsEntryValues;
	BitVector mCalleeSaved = new .() ~ delete _;
	LexicalScopes mScopes = new .() ~ delete _;
	/// The last instruction of the block so far that isn't for debugging.
	MachineInstr mLastNonDebug;
	VarLocMap mMap = new .() ~ delete _;

	// The locations that are valid at the current place: a set of numbers, and the numbers by variable. Backups of entry values are apart from the others.
	BitVector mOpen = new .() ~ delete _;
	Dictionary<DebugVariable, int32> mOpenVariables = new .() ~ delete _;
	Dictionary<DebugVariable, int32> mOpenBackups = new .() ~ delete _;

	Dictionary<FragmentKey, List<DIFragment>> mOverlaps = new .() ~ DeleteDictionaryAndValues!(_);
	Dictionary<MDNode, List<DIFragment>> mSeenFragments = new .() ~ DeleteDictionaryAndValues!(_);

	/// Debug values to insert behind instructions for copies, spills and restores.
	List<(MachineInstr mInst, int32 mLocation)> mTransfers = new .() ~ delete _;
	/// The same for entry values that take the place of lost ones.
	Dictionary<MachineInstr, List<int32>> mEntryTransfers = new .() ~ DeleteDictionaryAndValues!(_);
	/// The last instruction of the block that defined a register.
	Dictionary<MCRegister, MachineInstr> mRegisterDefs = new .() ~ delete _;

	static DIFragment FragmentOf(DebugVariable variable) => variable.mFragment ?? cWhole;

	// Open ranges

	/// Ends the range of the variable, and of its fragments that overlap.
	void Close(VarLoc location)
	{
		let open = location.IsBackup ? mOpenBackups : mOpenVariables;
		void CloseVariable(DebugVariable variable)
		{
			if (open.GetAndRemove(variable) case .Ok(let entry))
				mOpen.Remove(entry.value);
		}
		let variable = location.mVariable;
		CloseVariable(variable);
		if (!mOverlaps.TryGetValue(.(variable.mVariable, FragmentOf(variable)), let overlaps))
			return;
		for (let fragment in overlaps)
			CloseVariable(.(variable.mVariable, (fragment == cWhole) ? (DIFragment?)null : (DIFragment?)fragment, variable.mInlinedAt));
	}

	void Close(List<int32> numbers)
	{
		for (let number in numbers)
		{
			let location = mMap[number];
			(location.IsBackup ? mOpenBackups : mOpenVariables).Remove(location.mVariable);
			mOpen.Remove(number);
		}
	}

	void Open(int32 number)
	{
		let location = mMap[number];
		mOpen.Add(number);
		(location.IsBackup ? mOpenBackups : mOpenVariables).TryAdd(location.mVariable, number);
	}

	/// The open ones among these locations.
	void GetOpen(List<int32> numbers, List<int32> result)
	{
		for (let number in numbers)
		{
			if (mOpen[number])
				result.Add(number);
		}
	}

	VarLoc GetBackup(DebugVariable variable) => mOpenBackups.TryGetValue(variable, let number) ? mMap[number] : null;

	// Instructions

	bool IsOtherThanStackAndFrame(MachineOperand operand) => operand.IsReg && operand.Reg.IsValid && (operand.Reg.Physical != mStackPointer) &&
		(operand.Reg.Physical != mTRI.GetFrameRegister(mFunc));

	/// The slot of the only memory operand.
	VarLocPlace GetSpillPlace(MachineInstr inst)
	{
		let offset = mFunc.mFrameLowering.GetFrameIndexReference(mFunc, inst.MemOperands[0].PseudoValue.mFrameIndex, let register);
		return .OfSpill(register, offset);
	}

	/// The value of the variable changes, or the parameter does in the same way as the register, so that its entry value is still good.
	void RemoveEntryValue(MachineInstr inst, VarLoc entry)
	{
		// Skip the DBG_VALUE which is the debug entry value itself.
		if (inst == entry.mInst)
			return;
		// If the parameter's location is not register location, we can not track the entry value any more. It doesn't have the TransferInst which defines
		// register, so no Entry Value Transfers have been emitted already.
		let operand = inst[inst.DebugOperandRange.first];
		if (!operand.IsReg)
			return;
		// Try to get non-debug instruction responsible for the DBG_VALUE.
		MachineInstr transfer = null;
		if (operand.Reg.IsValid)
			mRegisterDefs.TryGetValue(operand.Reg.Physical, out transfer);
		// Case of the parameter's DBG_VALUE at the start of entry MBB.
		if ((transfer == null) && (mLastNonDebug == null) && (inst.mParent == mFunc.FirstBlock))
			return;
		// If the debug expression from the DBG_VALUE is not empty, we can assume the parameter's value has changed indicating that we should stop tracking its
		// entry value as well.
		if (DIExpr.IsEmpty((MDNode)inst.DebugExpression.Metadata) && (transfer != null) && mTII.IsCopyInstr(transfer) && (transfer[0].Reg == operand.Reg))
		{
			// If the DBG_VALUE comes from a copy instruction that copies the entry value, it means the parameter's value has not changed and we should be able
			// to use its entry value.
			for (let number in mMap.mBackups)
			{
				let location = mMap[number];
				if (mOpen[number] && (location.mEntryKind == .CopyBackup) && location.UsesRegister(operand.Reg.Physical) &&
					(location.mInst[location.mInst.DebugOperandRange.first].Reg == transfer[1].Reg))
					return;
			}
		}
		// Undo the transfer of the entry value.
		if ((transfer != null) && mEntryTransfers.TryGetValue(transfer, let emitted))
		{
			for (let number in emitted)
			{
				let location = mMap[number];
				if ((location.mVariable != entry.mVariable) || (location.mPlaces[0].mRegister != entry.mPlaces[0].mRegister) || (location.mExpression != entry.mExpression))
					continue;
				Close(location);
				delete mEntryTransfers.GetAndRemove(transfer).Value.value;
				break;
			}
		}
		Close(entry);
	}

	void TransferDebugValue(MachineInstr inst)
	{
		if (!inst.IsDebugValue)
			return;
		let variable = inst.DescribedVariable;
		// Check if this DBG_VALUE indicates a parameter's value changing. If that is the case, we should stop tracking its entry value.
		if (variable.mVariable.IsParameter)
		{
			if (let entry = GetBackup(variable))
				RemoveEntryValue(inst, entry);
		}
		let location = new VarLoc(inst);
		// End all previous ranges of the variable.
		Close(location);
		// An undef value only ends them.
		if (inst.IsUndefDebugValue)
			delete location;
		else
			Open(mMap.Insert(location));
	}

	/// Parameters that were in registers which are lost now may be described by the values that they had on entry.
	void EmitEntryValues(MachineInstr inst, List<int32> lost)
	{
		// Do not insert entry value locations after a terminator.
		if (inst.IsTerminator)
			return;
		for (let number in lost)
		{
			let variable = mMap[number].mVariable;
			if (!variable.mVariable.IsParameter)
				continue;
			let entry = GetBackup(variable);
			if (entry == null)
				continue;
			let added = mMap.Insert(new .(entry.mInst, .Value, entry.mExpression, entry.mPlaces[0].mRegister));
			if (!mEntryTransfers.TryGetValue(inst, var list))
				mEntryTransfers.Add(inst, list = new .());
			list.Add(added);
			Open(added);
		}
	}

	void TransferRegisterDef(MachineInstr inst)
	{
		// Meta Instructions do not affect the debug liveness of any register they define.
		if (inst.IsMetaInstruction)
			return;
		// Find the regs killed by MI, and find regmasks of preserved regs.
		let dead = scope List<MCRegister>();
		let masks = scope List<uint8*>();
		for (let operand in inst.mOperands)
		{
			// Remove ranges of all aliased registers. If this is a call, the stack pointer is the same behind it.
			if (operand.IsReg && operand.IsDef && operand.Reg.IsPhysical && !(inst.IsCall && (operand.Reg.Physical == mStackPointer)))
			{
				for (let alias_ in mTRI.Aliases(operand.Reg.Physical))
					dead.Add(alias_);
				mRegisterDefs[operand.Reg.Physical] = inst;
			}
			else if (operand.IsRegMask)
				masks.Add(operand.Mask);
		}
		// Erase VarLocs which reside in one of the dead registers. For performance reasons, it's critical to not iterate over the full set of open VarLocs.
		if (!masks.IsEmpty)
		{
			for (let (register, numbers) in mMap.mByRegister)
			{
				// Today all registers clobbered by a regmask that are not the stack pointer end ranges.
				if (register == mStackPointer)
					continue;
				bool isUsed = false;
				for (let number in numbers)
				{
					if (mOpen[number])
					{
						isUsed = true;
						break;
					}
				}
				if (!isUsed)
					continue;
				bool isClobbered = false;
				for (let mask in masks)
					isClobbered |= MachineOperand.Clobbers(mask, register);
				if (!isClobbered)
					continue;
				dead.Add(register);
				mRegisterDefs[register] = inst;
			}
		}
		if (dead.IsEmpty)
			return;
		dead.Sort();
		let lost = scope List<int32>();
		let isLost = scope HashSet<int32>();
		MCRegister previous = 0;
		for (let register in dead)
		{
			if (register == previous)
				continue;
			if (!mMap.mByRegister.TryGetValue(register, let numbers))
				continue;
			previous = register;
			for (let number in numbers)
			{
				if (mOpen[number] && isLost.Add(number))
					lost.Add(number);
			}
		}
		// Upstream's set keeps the order of insertion only up to this size.
		if (lost.Count > 32)
			lost.Sort();
		Close(lost);
		if (mEmitsEntryValues)
			EmitEntryValues(inst, lost);
	}

	/// Replaces the location of a variable, and notes the debug value for it.
	void InsertTransfer(MachineInstr inst, int32 number, TransferKind kind, VarLocPlace old, MCRegister newRegister)
	{
		let location = mMap[number];
		// End all previous ranges of VL.Var.
		Close(location);
		let place = (kind == .Spill) ? GetSpillPlace(inst) : VarLocPlace.OfRegister(newRegister);
		let added = mMap.Insert(location.With(old, place));
		Close(mMap[added]);
		Open(added);
		mTransfers.Add((inst, added));
	}

	void TransferRegisterCopy(MachineInstr inst)
	{
		if (!mTII.IsCopyInstr(inst) || !inst[0].IsDef)
			return;
		let dest = inst[0].Reg.Physical, source = inst[1].Reg.Physical;
		// We want to recognize instructions where destination register is callee saved register. If register that could be clobbered by the call is included,
		// there would be a great chance that it is going to be clobbered soon. It is more likely that previous register location, which is callee saved, is
		// going to stay unclobbered longer, even if it is killed.
		bool isCalleeSaved = false;
		for (let alias_ in mTRI.Aliases(dest))
			isCalleeSaved |= mCalleeSaved[alias_];
		if (!isCalleeSaved)
			return;
		// Remember an entry value movement. If we encounter a new debug value of a parameter describing only a moving of the value around, rather then modifying
		// it, we are still able to use the entry value if needed.
		if (IsOtherThanStackAndFrame(inst[0]))
		{
			for (let number in mMap.mBackups)
			{
				let location = mMap[number];
				if (!mOpen[number] || (location.mEntryKind != .Backup) || !location.UsesRegister(source))
					continue;
				let copy = mMap.Insert(new .(location.mInst, .CopyBackup, location.mExpression, dest));
				// Stop tracking the original entry value.
				Close(location);
				// Start tracking the entry value copy.
				Open(copy);
				break;
			}
		}
		if (!inst[1].IsKill)
			return;
		if (!mMap.mByRegister.TryGetValue(source, let numbers))
			return;
		for (let number in numbers)
		{
			if (!mOpen[number])
				continue;
			InsertTransfer(inst, number, .Copy, .OfRegister(source), dest);
			// FIXME: A comment should explain why it's correct to return early here, if that is in fact correct.
			return;
		}
	}

	bool IsSpill(MachineInstr inst)
	{
		// TODO: Handle multiple stores folded into one.
		if (!inst.HasOneMemOperand)
			return false;
		if (mTII.IsStoreToStackSlotPostFE(inst, let index).IsValid && mFunc.mFrame[index].mIsSpillSlot)
			return true;
		let memory = inst.MemOperands[0];
		return memory.IsStore && (memory.PseudoValue?.mKind == .FixedStack);
	}

	/// The register that a spill stores and that has no other use after it, or no register.
	static Register GetSpilledRegister(MachineInstr inst)
	{
		for (let operand in inst.mOperands)
		{
			if (!operand.IsUse)
				continue;
			// In a spill instruction generated by the InlineSpiller the spilled register has its kill flag set.
			if (operand.IsKill)
				return operand.Reg;
			// Check whether next instruction kills the spilled register.
			// FIXME: Current solution does not cover search for killed register in bundles and instructions further down the chain.
			if (!operand.Reg.IsValid || (inst.mNext == null))
				continue;
			for (let next in inst.mNext.mOperands)
			{
				if (next.IsUse && next.IsKill && (next.Reg == operand.Reg))
					return operand.Reg;
			}
		}
		return .None;
	}

	void TransferSpillOrRestore(MachineInstr inst)
	{
		VarLocPlace place = default;
		let isSpill = IsSpill(inst);
		// First, if there are any DBG_VALUEs pointing at a spill slot that is written to, then close the variable location. The value in memory will have
		// changed.
		if (isSpill)
		{
			place = GetSpillPlace(inst);
			// This spill location is being overwritten: emit an undef debug value for each variable.
			let killed = scope List<int32>();
			for (let number in GetOpen(mMap.mSpills, .. scope .()))
			{
				if (!mMap[number].Uses(place))
					continue;
				killed.Add(number);
				mTransfers.Add((inst, mMap.Insert(mMap[number].With(place, .OfRegister(0)))));
			}
			Close(killed);
			// Try to recognise spill and restore instructions that may create a new variable location.
			let register = GetSpilledRegister(inst);
			if (register.IsValid)
			{
				if (!mMap.mByRegister.TryGetValue(register.Physical, let numbers))
					return;
				for (let number in numbers)
				{
					if (!mOpen[number])
						continue;
					InsertTransfer(inst, number, .Spill, .OfRegister(register.Physical), 0);
					// FIXME: A comment should explain why it's correct to return early here, if that is in fact correct.
					return;
				}
				return;
			}
		}
		// FIXME: Handle folded restore instructions with more than one memory operand.
		if (!inst.HasOneMemOperand)
			return;
		if (!mTII.IsLoadFromStackSlotPostFE(inst, let index).IsValid || !mFunc.mFrame[index].mIsSpillSlot)
			return;
		place = GetSpillPlace(inst);
		for (let number in mMap.mSpills)
		{
			if (!mOpen[number] || !mMap[number].Uses(place))
				continue;
			InsertTransfer(inst, number, .Restore, place, inst[0].Reg.Physical);
			return;
		}
	}

	void Process(MachineInstr inst)
	{
		if (!inst.IsDebugInstr)
			mLastNonDebug = inst;
		TransferDebugValue(inst);
		TransferRegisterDef(inst);
		TransferRegisterCopy(inst);
		TransferSpillOrRestore(inst);
	}

	// The function

	/// Collects which fragments of a variable overlap.
	void AccumulateFragments(MachineInstr inst)
	{
		let variable = inst.DescribedVariable;
		let fragment = FragmentOf(variable);
		if (!mSeenFragments.TryGetValue(variable.mVariable, var seen))
			mSeenFragments.Add(variable.mVariable, seen = new .());
		let key = FragmentKey(variable.mVariable, fragment);
		if (mOverlaps.ContainsKey(key))
			return;
		let list = new List<DIFragment>();
		mOverlaps.Add(key, list);
		for (let other in seen)
		{
			if ((other.mOffset < fragment.mOffset + fragment.mSize) && (fragment.mOffset < other.mOffset + other.mSize))
			{
				list.Add(other);
				mOverlaps[.(variable.mVariable, other)].Add(fragment);
			}
		}
		seen.Add(fragment);
	}

	/// If no register, other than stack and frame pointer, was defined before, a parameter in a register can be described by the value on entry.
	void RecordEntryValue(MachineInstr inst, HashSet<MCRegister> defined)
	{
		let variable = inst.DescribedVariable;
		// If the debug variable does not describe a function parameter, or is inlined, we can not describe the current value of the parameter by its entry value.
		if (!variable.mVariable.IsParameter || (variable.mInlinedAt != null))
			return;
		let operand = inst[inst.DebugOperandRange.first];
		// Only consider parameters that are described using registers. Parameters that are passed on the stack are not yet supported, so ignore debug values that
		// are described by the frame or stack pointer. If a parameter's value has been propagated from the caller, the register may be defined already.
		if (!IsOtherThanStackAndFrame(operand) || defined.Contains(operand.Reg.Physical))
			return;
		// TODO: Add support for parameters that have a pre-existing debug expressions (e.g. fragments).
		let expression = (MDNode)inst.DebugExpression.Metadata;
		if (!DIExpr.IsEmpty(expression) && !DIExpr.IsDeref(expression))
			return;
		if (mOpenBackups.ContainsKey(variable))
			return;
		// Create the entry value and use it as a backup location until it is valid. It is valid until a parameter is not changed.
		Open(mMap.Insert(new .(inst, .Backup, DIExpr.PrependEntryValue(expression), operand.Reg.Physical)));
	}

	/// Locations at the start of a block: those that are valid at the end of all predecessors that were visited. Returns whether they changed.
	bool Join(MachineBasicBlock block, Dictionary<MachineBasicBlock, BitVector> ins, Dictionary<MachineBasicBlock, BitVector> outs,
		HashSet<MachineBasicBlock> visited, bool isArtificial)
	{
		let incoming = scope BitVector();
		bool isFirst = true;
		for (let pred in block.mPredecessors)
		{
			// Ignore preds that haven't been processed yet. This is essentially the same as initialising all variables to implicit top value which, when joined
			// with anything, has no effect.
			if (!visited.Contains(pred))
				continue;
			// Join is null in case of empty OutLocs from any of the pred.
			if (!outs.TryGetValue(pred, let out_))
				return false;
			if (isFirst)
				incoming.Set(out_);
			else
				incoming.Intersect(out_);
			isFirst = false;
		}
		// Filter out DBG_VALUES that are out of scope.
		if (!isArtificial)
		{
			for (int number = incoming.First; number >= 0; number = incoming.Next(number + 1))
			{
				if (!mScopes.Dominates(mMap[(.)number].mInst.mDebugLoc, block))
					incoming.Remove(number);
			}
		}
		if (!ins.TryGetValue(block, var known))
			ins.Add(block, known = new .());
		if (known.HasSameBits(incoming))
			return false;
		known.Set(incoming);
		return true;
	}

	static bool HasLine(MachineInstr inst) => (inst.mDebugLoc != null) && (inst.mDebugLoc.GetUInt("line") != 0);

	public bool ExtendRanges(MachineFunction func, bool emitsEntryValues, int blockLimit, int valueLimit)
	{
		// Skip functions without debug information, and those from NoDebug compilation units.
		let subprogram = func.mSource.Subprogram;
		if ((subprogram == null) || (subprogram.GetNode("unit").GetUInt("emissionKind") == 0))
			return false;
		mFunc = func;
		mTRI = func.mRegisterInfo;
		mTII = func.mInstrInfo;
		mStackPointer = func.mFrameLowering.InitialCFARegister;
		mEmitsEntryValues = emitsEntryValues;
		for (let info in func.mFrame.mCalleeSaved)
			mCalleeSaved.Add(info.mRegister);
		mScopes.ScanFunction(func);

		// Only in the case of entry MBB collect DBG_VALUEs representing function parameters in order to generate debug entry values for them.
		let defined = scope HashSet<MCRegister>();
		for (let inst in func.FirstBlock.Instructions)
		{
			for (let operand in inst.mOperands)
			{
				if (!operand.IsReg || !operand.IsDef || !operand.Reg.IsPhysical)
					continue;
				for (let alias_ in mTRI.Aliases(operand.Reg.Physical))
					defined.Add(alias_);
			}
			if (inst.IsDebugValue && mEmitsEntryValues)
				RecordEntryValue(inst, defined);
		}
		let artificial = scope HashSet<MachineBasicBlock>();
		int valueCount = 0;
		for (let block in func.Blocks)
		{
			bool isArtificial = true;
			for (let inst in block.Instructions)
			{
				if (inst.IsDebugValue)
				{
					AccumulateFragments(inst);
					valueCount++;
				}
				isArtificial &= !HasLine(inst);
			}
			if (isArtificial)
				artificial.Add(block);
		}
		let order = GraphUtils.GetReversePostOrder(func.FirstBlock, .. scope List<MachineBasicBlock>());
		if ((order.Count > blockLimit) && (valueCount > valueLimit))
			return false;
		let numbers = scope Dictionary<MachineBasicBlock, int>();
		let worklist = scope BitVector(order.Count), pending = scope BitVector(order.Count);
		for (let block in order)
			numbers.Add(block, @block.Index);
		worklist.AddAll();

		let ins = scope Dictionary<MachineBasicBlock, BitVector>(), outs = scope Dictionary<MachineBasicBlock, BitVector>();
		defer
		{
			for (let set in ins.Values)
				delete set;
			for (let set in outs.Values)
				delete set;
		}
		// This is a standard "union of predecessor outs" dataflow problem. To solve it, we perform join() and process() using the two worklist method until the
		// ranges converge.
		let visited = scope HashSet<MachineBasicBlock>();
		while (!worklist.IsEmpty)
		{
			for (int number = worklist.First; number >= 0; number = worklist.Next(number + 1))
			{
				let block = order[number];
				bool isNew = Join(block, ins, outs, visited, artificial.Contains(block));
				isNew |= visited.Add(block);
				if (!isNew)
					continue;
				// Now that we have started to extend ranges across BBs we need to examine spill, copy and restore instructions to see whether they operate with
				// registers that correspond to user variables. First load any pending inlocs.
				if (ins.TryGetValue(block, let incoming))
				{
					for (let location in incoming)
						Open((.)location);
				}
				mLastNonDebug = null;
				mRegisterDefs.Clear();
				for (var inst = block.mFirst; inst != null;)
				{
					let next = inst.NextBundle;
					// FIXME: This drops debug info for spills in terminator bundles; DBG_VALUE instructions can't be inserted after the bundle.
					bool hasTerminator = false;
					for (let member in inst.Bundle)
						hasTerminator |= member.IsTerminator;
					if (!hasTerminator)
					{
						for (let member in inst.Bundle)
						{
							if (!member.IsBundle)
								Process(member);
						}
					}
					inst = next;
				}
				// The open ranges at the end of the block.
				if (!outs.TryGetValue(block, var outgoing))
					outs.Add(block, outgoing = new .());
				if (!outgoing.HasSameBits(mOpen))
				{
					outgoing.Set(mOpen);
					for (let succ in block.mSuccessors)
						pending.Add(numbers[succ]);
				}
				mOpen.Clear();
				mOpenVariables.Clear();
				mOpenBackups.Clear();
			}
			worklist.Set(pending);
			pending.Clear();
		}

		void InsertAfter(MachineInstr inst, int32 number) => inst.mParent.Insert(mMap[number].BuildDebugValue(func), inst.NextBundle);
		for (let (inst, number) in mTransfers)
			InsertAfter(inst, number);
		for (let (inst, list) in mEntryTransfers)
		{
			for (let number in list)
				InsertAfter(inst, number);
		}
		// Deferred inlocs will not have had any DBG_VALUE insts created; do that now.
		for (let (block, set) in ins)
		{
			for (let number in set)
			{
				let location = mMap[(.)number];
				if (!location.IsBackup)
					block.Insert(location.BuildDebugValue(func), block.mFirst);
			}
		}
		return true;
	}
}
