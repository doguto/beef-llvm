// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/LiveDebugValues/InstrRefBasedImpl.h and .cpp (machine locations and values)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen.LiveDebugValues;

/// A value: the block and the instruction in it that define it, or 0 for a PHI at the start of the block, and the machine location where that happens.
struct ValueIDNum : IHashable
{
	public uint64 mValue;

	public const Self cEmpty = .(uint64.MaxValue);

	public this(uint64 value)
	{
		mValue = value;
	}

	public this(int block, int inst, int location)
	{
		mValue = (uint64)block | ((uint64)inst << 20) | ((uint64)location << 40);
	}

	public int Block => (int)(mValue & 0xFFFFF);
	public int Inst => (int)((mValue >> 20) & 0xFFFFF);
	public int Loc => (int)(mValue >> 40);
	public bool IsPHI => Inst == 0;
	public int GetHashCode() => (int)(mValue &* 0x9E3779B97F4A7C15UL);
	[Commutable]
	public static bool operator==(Self a, Self b) => a.mValue == b.mValue;
}

/// The values in all machine locations at one end of each block.
class FuncValueTable
{
	List<ValueIDNum[]> mTables = new .() ~ DeleteContainerAndItems!(_);

	public this(int blockCount, int locationCount)
	{
		for (int i < blockCount)
		{
			let table = new ValueIDNum[locationCount];
			for (int j < locationCount)
				table[j] = .cEmpty;
			mTables.Add(table);
		}
	}

	public ValueIDNum[] this[MachineBasicBlock block] => mTables[block.mNumber];
	public ValueIDNum[] this[int block] => mTables[block];
	public void Eject(MachineBasicBlock block) => DeleteAndNullify!(mTables[block.mNumber]);
}

/// What there is to know about a variable location besides the values.
struct DbgValueProperties
{
	public MDNode mExpression;
	public bool mIsIndirect;
	public bool mIsVariadic;

	public this(MDNode expression, bool isIndirect, bool isVariadic)
	{
		mExpression = expression;
		mIsIndirect = isIndirect;
		mIsVariadic = isVariadic;
	}

	public this(MachineInstr inst)
	{
		mIsVariadic = inst.IsDebugValueList;
		mExpression = (.)inst.DebugExpression.Metadata;
		mIsIndirect = inst.IsIndirectDebugValue;
	}

	public bool IsJoinable(DbgValueProperties other) => DIExpr.IsEqual(mExpression, mIsIndirect, other.mExpression, other.mIsIndirect);
	public int LocationOpCount => mIsVariadic ? (.)DIExpr.GetNumLocationOperands(mExpression) : 1;
	[Commutable]
	public static bool operator==(Self a, Self b) => (a.mExpression == b.mExpression) && (a.mIsIndirect == b.mIsIndirect) && (a.mIsVariadic == b.mIsVariadic);
}

/// One operand of a variable location: a value or a constant.
struct DbgOp
{
	public ValueIDNum mID = .cEmpty;
	public MachineOperand mOperand = default;
	public bool mIsConst = false;

	public this()
	{
	}

	public this(ValueIDNum id)
	{
		mID = id;
	}

	public this(MachineOperand operand)
	{
		mOperand = operand;
		mOperand.mParent = null;
		mIsConst = true;
	}
}

/// The same after a machine location was chosen for the value.
struct ResolvedDbgOp
{
	public int32 mLoc = -1;
	public MachineOperand mOperand = default;
	public bool mIsConst = false;

	public this(int loc)
	{
		mLoc = (.)loc;
	}

	public this(MachineOperand operand)
	{
		mOperand = operand;
		mOperand.mParent = null;
		mIsConst = true;
	}
}

/// Gives numbers to operands: the lowest bit tells whether it is a constant.
class DbgOpIDMap
{
	public const uint32 cUndef = 0xFFFFFFFF;

	List<ValueIDNum> mValues = new .() ~ delete _;
	List<MachineOperand> mConstants = new .() ~ delete _;
	Dictionary<ValueIDNum, uint32> mValueIDs = new .() ~ delete _;

	public static bool IsConst(uint32 id) => ((id & 1) != 0) && (id != cUndef);

	public uint32 Insert(DbgOp op)
	{
		var op;
		if (op.mIsConst)
		{
			for (int i < mConstants.Count)
			{
				if (mConstants[i].IsIdenticalTo(op.mOperand))
					return (uint32)i * 2 + 1;
			}
			mConstants.Add(op.mOperand);
			return (uint32)(mConstants.Count - 1) * 2 + 1;
		}
		if (op.mID == .cEmpty)
			return cUndef;
		if (mValueIDs.TryAdd(op.mID, let key, var id))
		{
			*id = (uint32)mValues.Count * 2;
			mValues.Add(op.mID);
		}
		return *id;
	}

	public DbgOp Find(uint32 id)
	{
		if (id == cUndef)
			return .();
		if (IsConst(id))
			return .(mConstants[id >> 1]);
		return .(mValues[id >> 1]);
	}
}

/// The place of a variable at one point of the program.
struct DbgValue
{
	public const int cMaxOps = 8;

	public enum Kind : uint8
	{
		/// A DBG_VALUE $noreg, only in the transfer function.
		case Undef,
		/// A combination of constants and values.
			Def,
		/// Incoming values to mBlock differ, those must be joined by a PHI.
			VPHI,
		/// Nothing known. Used as initializer, and for blocks where the variable has no location.
			NoVal;
	}

	uint32[cMaxOps] mOps;
	public int32 mCount;
	public int32 mBlock;
	public DbgValueProperties mProperties;
	public Kind mKind;

	public this(Span<uint32> ops, DbgValueProperties properties)
	{
		mOps = default;
		mCount = 0;
		mBlock = 0;
		mProperties = properties;
		mKind = .Def;
		bool isUndef = ops.Length > cMaxOps;
		for (let op in ops)
			isUndef |= op == DbgOpIDMap.cUndef;
		if (isUndef)
			mKind = .Undef;
		else
			SetOps(ops);
	}

	public this(int block, DbgValueProperties properties, Kind kind)
	{
		mOps = default;
		mCount = 0;
		mBlock = (.)block;
		mProperties = properties;
		mKind = kind;
	}

	public void SetOps(Span<uint32> ops) mut
	{
		mCount = (.)ops.Length;
		for (int i < mCount)
			mOps[i] = ops[i];
	}

	public uint32 this[int index] => (mCount == 0) ? DbgOpIDMap.cUndef : mOps[index];
	public int LocationOpCount => mProperties.LocationOpCount;

	public bool HasOps(Span<uint32> ops)
	{
		if (ops.Length != mCount)
			return false;
		for (int i < mCount)
		{
			if (ops[i] != mOps[i])
				return false;
		}
		return true;
	}

	bool HasSameOps(Self other)
	{
		if (other.mCount != mCount)
			return false;
		for (int i < mCount)
		{
			if (other.mOps[i] != mOps[i])
				return false;
		}
		return true;
	}

	[Commutable]
	public static bool operator==(Self a, Self b)
	{
		if ((a.mKind != b.mKind) || (a.mProperties != b.mProperties))
			return false;
		switch (a.mKind)
		{
		case .Def: return a.HasSameOps(b);
		case .NoVal: return a.mBlock == b.mBlock;
		case .VPHI: return (a.mBlock == b.mBlock) && a.HasSameOps(b);
		case .Undef: return true;
		}
	}

	/// Whether the constants are at the same places in both.
	public bool HasJoinableOps(Self other)
	{
		if (IsUnjoinedPHI || other.IsUnjoinedPHI)
			return true;
		for (int i < LocationOpCount)
		{
			if (DbgOpIDMap.IsConst(this[i]) != DbgOpIDMap.IsConst(other[i]))
				return false;
		}
		return true;
	}

	public bool IsUnjoinedPHI => (mKind == .VPHI) && (mCount == 0);
	public bool HasIdenticalValidOps(Self other) => (mCount != 0) && HasSameOps(other);
}

/// Knows which value is in each register and spill slot. Locations are numbered when they are first seen.
class MLocTracker
{
	/// Beyond that many stack slots, new ones aren't tracked.
	const int cStackWorkingSetLimit = 250;

	/// A part of a stack slot.
	public struct SlotPos : IHashable
	{
		public int32 mSize;
		public int32 mOffset;

		public this(int size, int offset)
		{
			mSize = (.)size;
			mOffset = (.)offset;
		}

		public int GetHashCode() => mSize &* 65536 &+ mOffset;
		[Commutable]
		public static bool operator==(Self a, Self b) => (a.mSize == b.mSize) && (a.mOffset == b.mOffset);
	}

	public MachineFunction mFunc;
	TargetInstrInfo mTII;
	TargetRegisterInfo mTRI;
	/// The value in each location.
	public List<ValueIDNum> mValues = new .() ~ delete _;
	/// The location of each register, and behind these of each part of each spill slot, or -1.
	public List<int32> mIDToLoc = new .() ~ delete _;
	/// The inverse.
	public List<int32> mLocToID = new .() ~ delete _;
	public HashSet<MCRegister> mSPAliases = new .() ~ delete _;
	List<(MCRegister base_, int64 offset)> mSpillLocs = new .() ~ delete _;
	int mCurBlock = -1;
	public readonly int mNumRegs;
	public int mNumSlotIndices;
	/// Register masks seen in the block, with the number of the instruction. The masks are those of operands, which don't move meanwhile.
	public List<(uint8* mask, int32 inst)> mMasks = new .() ~ delete _;
	public Dictionary<SlotPos, int32> mSlotIndices = new .() ~ delete _;
	public List<SlotPos> mSlotPositions = new .() ~ delete _;

	public this(MachineFunction func)
	{
		mFunc = func;
		mTII = func.mInstrInfo;
		mTRI = func.mRegisterInfo;
		mNumRegs = mTRI.NumRegisters;
		for (int i < mNumRegs)
			mIDToLoc.Add(-1);
		// Always track SP. This avoids the implicit clobbering caused by regmasks from affectings its values. (LiveDebugValues disbelieves calls and regmasks
		// that claim to clobber SP).
		let stackPointer = func.mFrameLowering.InitialCFARegister;
		if (stackPointer != 0)
		{
			TrackIfNeeded(stackPointer);
			for (let alias_ in mTRI.Aliases(stackPointer))
				mSPAliases.Add(alias_);
		}
		// Build some common stack positions -- full registers being spilt to the stack.
		for (int size = 8; size <= 512; size *= 2)
			AddSlotPosition(.(size, 0));
		// Traverse all the subreg idxes, and ensure there's an index for them. Duplicates are no problem: we're interested in their position in the stack slot,
		// we don't want to type the slot.
		for (int i = 1; i < mTRI.NumSubRegIndices; i++)
		{
			let info = mTRI.GetSubRegIndexInfo(i);
			// Some subregs have -1, -2 and so forth fed into their fields, to mean special backend things. Ignore those.
			if ((info.mSize >= 0) && (info.mOffset >= 0))
				AddSlotPosition(.(info.mSize, info.mOffset));
		}
		// There may also be strange register class sizes (think x86 fp80s).
		for (int i < mTRI.NumRegClasses)
		{
			let size = mTRI.GetRegClass(i).mRegSize;
			// We might see special reserved values as sizes, and classes for other stuff the machine tries to model. If it's more than 512 bits, then it is very
			// unlikely to be a register than can be spilt.
			if (size <= 512)
				AddSlotPosition(.(size, 0));
		}
		mNumSlotIndices = mSlotPositions.Count;
	}

	void AddSlotPosition(SlotPos position)
	{
		if (mSlotIndices.TryAdd(position, (.)mSlotPositions.Count))
			mSlotPositions.Add(position);
	}

	public int NumLocs => mValues.Count;
	/// The number of a part of a slot in mIDToLoc. Slots count from 1.
	public int GetSpillID(int slot, int index) => mNumRegs + (slot - 1) * mNumSlotIndices + index;
	public int GetSpillID(int slot, SlotPos position) => GetSpillID(slot, mSlotIndices[position]);
	/// The same for the part of a register in the slot.
	public int GetSubRegSpillID(int slot, int subReg)
	{
		let info = mTRI.GetSubRegIndexInfo(subReg);
		return GetSpillID(slot, SlotPos(info.mSize, info.mOffset));
	}
	public int SlotOfID(int id) => (id - mNumRegs) / mNumSlotIndices + 1;
	SlotPos PositionOfID(int id) => mSlotPositions[(id - mNumRegs) % mNumSlotIndices];
	public bool IsSpill(int loc) => mLocToID[loc] >= mNumRegs;
	/// The register of a location that isn't a spill slot.
	public MCRegister RegisterOf(int loc) => (.)mLocToID[loc];

	/// Fills all locations with PHI values, as at the start of a block about which nothing is known yet.
	public void SetMPhis(int block)
	{
		mCurBlock = block;
		for (int i < mValues.Count)
			mValues[i] = .(block, 0, i);
	}

	/// Locations that were found after the table was made have PHI values.
	public void Load(ValueIDNum[] values, int block)
	{
		mCurBlock = block;
		for (int i < mValues.Count)
			mValues[i] = (i < values.Count) ? values[i] : ValueIDNum(block, 0, i);
	}

	/// Forgets what belongs to a block.
	public void Reset() => mMasks.Clear();

	/// Starts tracking a register. It has the value it had at the start of the block, or that of the last call which clobbered it.
	int32 Track(MCRegister register)
	{
		let loc = (int32)mValues.Count;
		ValueIDNum value = .(mCurBlock, 0, loc);
		for (int i = mMasks.Count - 1; i >= 0; i--)
		{
			if (MachineOperand.Clobbers(mMasks[i].mask, register))
			{
				value = .(mCurBlock, mMasks[i].inst, loc);
				break;
			}
		}
		mValues.Add(value);
		mLocToID.Add((.)register);
		return loc;
	}

	public int TrackIfNeeded(MCRegister register)
	{
		if (mIDToLoc[register] < 0)
			mIDToLoc[register] = Track(register);
		return mIDToLoc[register];
	}

	public bool IsTracked(MCRegister register) => mIDToLoc[register] >= 0;

	/// Records a definition of a register by an instruction.
	public void DefReg(MCRegister register, int block, int inst)
	{
		let loc = TrackIfNeeded(register);
		mValues[loc] = .(block, inst, loc);
	}

	public void SetReg(MCRegister register, ValueIDNum value) => mValues[TrackIfNeeded(register)] = value;
	public ValueIDNum ReadReg(MCRegister register) => mValues[TrackIfNeeded(register)];
	/// The location of a register that is tracked.
	public int GetRegLoc(MCRegister register)
	{
		Runtime.Assert(mIDToLoc[register] >= 0, "the register is not tracked");
		return mIDToLoc[register];
	}

	public void WriteRegMask(uint8* mask, int block, int inst)
	{
		// Def any register we track have that isn't preserved. The regmask terminates the liveness of a register, meaning its value can't be relied upon --
		// we represent this by giving it a new value.
		for (int i < mValues.Count)
		{
			let id = mLocToID[i];
			if ((id < mNumRegs) && !mSPAliases.Contains((.)id) && MachineOperand.Clobbers(mask, (.)id))
				mValues[i] = .(block, inst, i);
		}
		mMasks.Add((mask, (.)inst));
	}

	/// The number of a stack slot, or 0 if it can't be tracked.
	public int GetSpillSlot(MCRegister base_, int64 offset)
	{
		for (int i < mSpillLocs.Count)
		{
			if ((mSpillLocs[i].base_ == base_) && (mSpillLocs[i].offset == offset))
				return i + 1;
		}
		// If there is no location, and we have reached the limit of how many stack slots to track, then don't track this one.
		if (mSpillLocs.Count >= cStackWorkingSetLimit)
			return 0;
		// Spill location is untracked: create record for this one, and all subregister slots too.
		mSpillLocs.Add((base_, offset));
		for (int i < mNumSlotIndices)
		{
			let loc = mValues.Count;
			mIDToLoc.Add((.)loc);
			mLocToID.Add((.)GetSpillID(mSpillLocs.Count, i));
			mValues.Add(.(mCurBlock, 0, loc));
		}
		return mSpillLocs.Count;
	}

	/// A DBG_VALUE or DBG_VALUE_LIST for a variable in some locations, or without a location if there are none.
	public MachineInstr EmitLoc(Span<ResolvedDbgOp> ops, DebugVariable variable, MDNode debugLoc, DbgValueProperties properties)
	{
		let count = properties.LocationOpCount;
		var expression = properties.mExpression;
		var isIndirect = properties.mIsIndirect;
		let operands = scope List<MachineOperand>();
		bool isUndef = ops.IsEmpty;
		for (int i = 0; (i < count) && !isUndef; i++)
		{
			let op = ops[i];
			if (op.mIsConst)
			{
				operands.Add(op.mOperand);
				continue;
			}
			let id = mLocToID[op.mLoc];
			if (id < mNumRegs)
			{
				operands.Add(.Use((MCRegister)id));
				continue;
			}
			let position = PositionOfID(id);
			// TODO: support variables that are located in spill slots, with non-zero offsets from the start of the spill slot. It would require some more complex
			// DIExpression calculations. This doesn't seem to be produced by LLVM right now, so don't try and support it. Accept no-subregister slots and
			// subregisters where the offset is zero. The consumer should already have type information to work out how large the variable is.
			if (position.mOffset != 0)
			{
				isUndef = true;
				break;
			}
			let spill = mSpillLocs[SlotOfID(id) - 1];
			// There are several ways we can dereference things, and several inputs to consider:
			// * NRVO variables will appear with IsIndirect set, but should have nothing else in their DIExpressions,
			// * Variables with DW_OP_stack_value in their expr already need an explicit dereference of the stack location,
			// * Values that don't match the variable size need DW_OP_deref_size,
			// * Everything else can just become a simple location expression.

			// We need to use deref_size whenever there's a mismatch between the size of value and the size of variable portion being read. Additionally, we should
			// use it whenever dealing with stack_value fragments, to avoid the consumer having to determine the deref size from DW_OP_piece.
			bool useDerefSize = false;
			let valueSize = position.mSize;
			if (variable.mFragment.HasValue)
				useDerefSize = ((int64)variable.mFragment.Value.mSize != valueSize) || DIExpr.IsComplex(expression);
			else if (let size = DebugInfo.GetVariableSize(variable.mVariable))
				useDerefSize = (int64)size != valueSize;
			// https://github.com/llvm/llvm-project/issues/64093 In particular circumstances, the deref size would be larger than the address.
			if (valueSize > mFunc.DataLayout.GetPointerSpec(0).mBits)
				useDerefSize = false;
			let offsetOps = scope List<uint64>();
			DIExpr.AppendOffset(offsetOps, spill.offset);
			bool isStackValue = false;
			if (properties.mIsIndirect)
			{
				// This is something like an NRVO variable, where the pointer has been spilt to the stack. It should end up being a memory location, with the pointer
				// to the variable loaded off the stack with a deref.
				offsetOps.Add(DIExpr.cDeref);
			}
			else if (useDerefSize && DIExpr.IsSingleLocation(expression))
			{
				// We're loading a value off the stack that's not the same size as the variable. Add / subtract stack offset, explicitly deref with a size, and add
				// DW_OP_stack_value if not already present.
				offsetOps.Add(DIExpr.cDerefSize);
				offsetOps.Add((.)valueSize / 8);
				isStackValue = true;
			}
			else if (DIExpr.IsComplex(expression) || properties.mIsVariadic)
			{
				// A variable with no size ambiguity, but with extra elements in it's expression. Manually dereference the stack location.
				offsetOps.Add(DIExpr.cDeref);
			}
			else
			{
				// A plain value that has been spilt to the stack, with no further context. Request a location expression, marking the DBG_VALUE as IsIndirect.
				isIndirect = true;
			}
			expression = DIExpr.AppendOpsToArg(expression, offsetOps, (.)i, isStackValue);
			operands.Add(.Use(spill.base_));
		}
		if (isUndef)
		{
			operands.Clear();
			for (int i < count)
				operands.Add(.Use(.None));
			expression = properties.mExpression;
			isIndirect = false;
		}
		if (!properties.mIsVariadic)
			return mFunc.CreateDebugValue(debugLoc, isIndirect, operands[0], variable.mVariable, expression);
		let inst = mFunc.CreateInstr(TargetOpcode.DBG_VALUE_LIST, debugLoc);
		inst.Add(.Metadata(variable.mVariable));
		inst.Add(.Metadata(expression));
		for (let operand in operands)
			inst.Add(operand);
		return inst;
	}
}
