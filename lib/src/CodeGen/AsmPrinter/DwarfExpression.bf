// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/AsmPrinter/DwarfExpression.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.BinaryFormat;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// A register, or the memory it points to.
struct MachineLocation
{
	public Register mRegister;
	public bool mIsIndirect;

	public this(Register register, bool isIndirect = false)
	{
		mRegister = register;
		mIsIndirect = isIndirect;
	}

	public static bool operator==(Self a, Self b) => (a.mRegister == b.mRegister) && (a.mIsIndirect == b.mIsIndirect);
}

/// Goes through the operations of a DIExpression.
class DIExpressionCursor
{
	public List<uint64> mElements = new .() ~ delete _;
	public int mPosition;

	public this(MDNode expression)
	{
		if (expression != null)
			DIExpr.GetElements(expression, mElements);
	}

	public this(Span<uint64> elements)
	{
		mElements.AddRange(elements);
	}

	public bool HasMore => mPosition < mElements.Count;
	/// The current operation, or null at the end.
	public uint64? Peek => HasMore ? mElements[mPosition] : null;
	int NextPosition => mPosition + 1 + DIExpressionText.NumArgs(mElements[mPosition]);
	public uint64? PeekNext => (HasMore && (NextPosition < mElements.Count)) ? mElements[NextPosition] : null;
	/// An argument of the current operation.
	public uint64 GetArg(int index) => mElements[mPosition + 1 + index];
	public void Skip() => mPosition = NextPosition;

	public DIFragment? Fragment
	{
		get
		{
			for (int i = mPosition; i < mElements.Count; i += 1 + DIExpressionText.NumArgs(mElements[i]))
			{
				if (mElements[i] == DIExpr.cFragment)
					return DIFragment(mElements[i + 2], mElements[i + 1]);
			}
			return null;
		}
	}

	/// Whether the rest contains an operation.
	public bool HasOperation(uint64 op)
	{
		for (int i = mPosition; i < mElements.Count; i += 1 + DIExpressionText.NumArgs(mElements[i]))
		{
			if (mElements[i] == op)
				return true;
		}
		return false;
	}

	/// Whether only dereferences are left, and then maybe a fragment.
	public bool IsMemoryLocation
	{
		get
		{
			for (int i = mPosition; i < mElements.Count; i += 1 + DIExpressionText.NumArgs(mElements[i]))
			{
				if ((mElements[i] != DIExpr.cDeref) && (mElements[i] != DIExpr.cFragment))
					return false;
			}
			return true;
		}
	}
}

/// Turns locations and DIExpressions into DWARF expressions, wherever these go.
abstract class DwarfExpression
{
	/// A part of a location. The size is zero for a whole register.
	struct RegisterPart
	{
		public int64 mDwarfNumber;
		public int mSize;
		public StringView mComment;

		public this(int64 dwarfNumber, int size, StringView comment)
		{
			mDwarfNumber = dwarfNumber;
			mSize = size;
			mComment = comment;
		}
	}

	enum LocationKind : uint8
	{
		Unknown, Register, Memory, Implicit
	}

	bool mIsEmittingEntryValue;
	protected DwarfCompileUnit mUnit;
	List<RegisterPart> mRegisters = new .() ~ delete _;
	uint64 mOffsetInBits;
	int mSubRegisterSize;
	int mSubRegisterOffset;
	LocationKind mKind;
	LocationKind mSavedKind;
	bool mIsEntryValue;
	bool mIsIndirect;
	/// Whether this is the value of a call site parameter, which is no location.
	public bool mIsParameterValue;
	int mVersion;
	public uint8? mTagOffset;

	protected this(int version, DwarfCompileUnit unit)
	{
		mVersion = version;
		mUnit = unit;
	}

	public bool IsUnknownLocation => mKind == .Unknown;

	protected abstract void EmitOp(uint64 op, StringView comment = "");
	protected abstract void EmitSigned(int64 value);
	protected abstract void EmitUnsigned(uint64 value);
	protected abstract void EmitData1(uint8 value);
	protected abstract void EmitBaseTypeRef(uint64 index);
	/// What is emitted goes to a buffer until this is disabled again.
	protected abstract void EnableTemporaryBuffer();
	protected abstract void DisableTemporaryBuffer();
	protected abstract int TemporaryBufferSize { get; }
	protected abstract void CommitTemporaryBuffer();
	protected abstract bool IsFrameRegister(TargetRegisterInfo registerInfo, Register register);

	void EmitConstu(uint64 value)
	{
		if (value < 32)
			EmitOp(Dwarf.DW_OP_lit0 + value);
		else if (value == uint64.MaxValue)
		{
			EmitOp(Dwarf.DW_OP_lit0);
			EmitOp(Dwarf.DW_OP_not);
		}
		else
		{
			EmitOp(Dwarf.DW_OP_constu);
			EmitUnsigned(value);
		}
	}

	void AddReg(int64 register, StringView comment)
	{
		mKind = .Register;
		if (register < 32)
			EmitOp(Dwarf.DW_OP_reg0 + (uint64)register, comment);
		else
		{
			EmitOp(Dwarf.DW_OP_regx, comment);
			EmitUnsigned((.)register);
		}
	}

	void AddBReg(int64 register, int64 offset)
	{
		if (register < 32)
			EmitOp(Dwarf.DW_OP_breg0 + (uint64)register);
		else
		{
			EmitOp(Dwarf.DW_OP_bregx);
			EmitUnsigned((.)register);
		}
		EmitSigned(offset);
	}

	void AddOpPiece(uint64 size, uint64 offset = 0)
	{
		if (size == 0)
			return;
		if ((offset > 0) || (size % 8 != 0))
		{
			EmitOp(Dwarf.DW_OP_bit_piece);
			EmitUnsigned(size);
			EmitUnsigned(offset);
		}
		else
		{
			EmitOp(Dwarf.DW_OP_piece);
			EmitUnsigned(size / 8);
		}
		mOffsetInBits += size;
	}

	/// Finds the DWARF registers that make up a register, of which maxSize bits matter.
	bool AddMachineReg(TargetRegisterInfo registerInfo, Register register, uint64 maxSize)
	{
		if (!register.IsPhysical)
		{
			if (IsFrameRegister(registerInfo, register))
			{
				mRegisters.Add(.(-1, 0, ""));
				return true;
			}
			return false;
		}
		let physical = register.Physical;
		int64 number = registerInfo.GetDwarfRegNum(physical);
		if (number >= 0)
		{
			mRegisters.Add(.(number, 0, ""));
			return true;
		}
		// A part of a register that has a number
		for (let superReg in registerInfo.SuperRegs(physical))
		{
			number = registerInfo.GetDwarfRegNum(superReg);
			if (number >= 0)
			{
				let info = registerInfo.GetSubRegIndexInfo(registerInfo.GetSubRegIndex(superReg, physical));
				mRegisters.Add(.(number, 0, "super-register"));
				mSubRegisterSize = info.mSize;
				mSubRegisterOffset = info.mOffset;
				return true;
			}
		}
		// A sequence of registers that have numbers
		int position = 0;
		let registerSize = registerInfo.GetMinimalClass(physical).mRegSize;
		let coverage = scope BitVector(registerSize);
		for (let part in registerInfo.SubRegs(physical))
		{
			let info = registerInfo.GetSubRegIndexInfo(registerInfo.GetSubRegIndex(physical, part));
			int size = info.mSize;
			int offset = info.mOffset;
			number = registerInfo.GetDwarfRegNum(part);
			if ((number < 0) || (offset + size > registerSize))
				continue;
			bool isCovered = true;
			for (int i = offset; i < offset + size; i++)
			{
				if (!coverage[i])
					isCovered = false;
			}
			if (((uint64)offset < maxSize) && !isCovered)
			{
				if (offset > position)
					mRegisters.Add(.(-1, offset - position, "no DWARF register encoding"));
				if ((offset == 0) && ((uint64)size >= maxSize))
					mRegisters.Add(.(number, 0, "sub-register"));
				else
					mRegisters.Add(.(number, (.)Math.Min((uint64)size, maxSize - (uint64)offset), "sub-register"));
			}
			for (int i = offset; i < offset + size; i++)
				coverage[i] = true;
			position = offset + size;
		}
		if (position == 0)
			return false;
		if (position < registerSize)
			mRegisters.Add(.(-1, registerSize - position, "no DWARF register encoding"));
		return true;
	}

	void AddStackValue()
	{
		if (mVersion >= 4)
			EmitOp(Dwarf.DW_OP_stack_value);
	}

	public void AddUnsignedConstant(uint64 value)
	{
		mKind = .Implicit;
		EmitConstu(value);
	}

	public void AddUnsignedConstant(APInt value)
	{
		mKind = .Implicit;
		int offset = 0;
		while (offset < value.Width)
		{
			AddUnsignedConstant(value.GetWord(offset / 64));
			if ((offset == 0) && (value.Width <= 64))
				break;
			AddStackValue();
			AddOpPiece((.)Math.Min(value.Width - offset, 64), (.)offset);
			offset += 64;
		}
	}

	public void AddConstantFP(APInt bits)
	{
		let numBytes = bits.Width / 8;
		if ((numBytes != 4) && (numBytes != 8))
			return;
		EmitOp(Dwarf.DW_OP_implicit_value);
		EmitUnsigned((.)numBytes);
		for (int i < numBytes)
			EmitData1((uint8)(bits.GetWord(0) >> (i * 8)));
	}

	public void AddBooleanConstant(int64 value)
	{
		mKind = .Implicit;
		EmitOp((value == 0) ? Dwarf.DW_OP_lit0 : Dwarf.DW_OP_lit1);
	}

	public void AddSignedConstant(int64 value)
	{
		mKind = .Implicit;
		EmitOp(Dwarf.DW_OP_consts);
		EmitSigned(value);
	}

	public void SetMemoryLocationKind() => mKind = .Memory;

	bool GiveUp()
	{
		mRegisters.Clear();
		mKind = .Unknown;
		return false;
	}

	/// Masks out a part of a register unless the next operation emits a piece anyway.
	void MaskSubRegister(DIExpressionCursor cursor)
	{
		let next = cursor.Peek;
		if ((mSubRegisterSize == 0) || !next.HasValue || (next.Value == DIExpr.cFragment))
			return;
		if (mSubRegisterOffset > 0)
		{
			EmitConstu((.)mSubRegisterOffset);
			EmitOp(Dwarf.DW_OP_shr);
		}
		// Upstream passes the mask through 32 bits.
		EmitConstu((uint32)(((uint64)1 << mSubRegisterSize) - 1));
		EmitOp(Dwarf.DW_OP_and);
	}

	/// Emits a register location. May take an offset from the start of the expression. Returns false if there is no DWARF
	/// register for it.
	public bool AddMachineRegExpression(TargetRegisterInfo registerInfo, DIExpressionCursor cursor, Register register)
	{
		let fragment = cursor.Fragment;
		if (!AddMachineReg(registerInfo, register, fragment.HasValue ? fragment.Value.mSize : (uint64)(uint32.MaxValue - 1)))
		{
			mKind = .Unknown;
			return false;
		}
		let op = cursor.Peek;
		let isComplex = op.HasValue && (op.Value != DIExpr.cFragment);
		if ((isComplex || mIsEmittingEntryValue) && (mRegisters.Count > 1))
		{
			if (mIsEmittingEntryValue)
				CancelEntryValue();
			return GiveUp();
		}
		// A simple location. Call site parameters are values, not locations.
		if ((!mIsParameterValue && (mKind != .Memory) && !isComplex) || mIsEntryValue)
		{
			uint64 size = 0;
			for (let part in mRegisters)
			{
				size += (.)part.mSize;
				if (part.mDwarfNumber >= 0)
					AddReg(part.mDwarfNumber, part.mComment);
				if (fragment.HasValue && (size > fragment.Value.mSize))
					break;
				AddOpPiece((.)part.mSize);
			}
			if (mIsEntryValue)
			{
				FinalizeEntryValue();
				if (!mIsIndirect && !mIsParameterValue && !isComplex && (mVersion >= 4))
					EmitOp(Dwarf.DW_OP_stack_value);
			}
			mRegisters.Clear();
			MaskSubRegister(cursor);
			return true;
		}
		if ((mVersion < 4) && cursor.HasOperation(DIExpr.cStackValue))
			return GiveUp();
		if (mRegisters.Count > 1)
			return GiveUp();
		let number = mRegisters[0].mDwarfNumber;
		int64 offset = 0;
		if (op.HasValue && (op.Value == DIExpr.cPlusUconst))
		{
			if (cursor.GetArg(0) <= int32.MaxValue)
			{
				offset = (.)cursor.GetArg(0);
				cursor.Skip();
			}
		}
		else if (op.HasValue && (op.Value == DIExpr.cConstu))
		{
			let value = cursor.GetArg(0);
			let next = cursor.PeekNext;
			if (next.HasValue && (next.Value == DIExpr.cPlus) && (value <= int32.MaxValue))
			{
				offset = (.)value;
				cursor.Skip();
				cursor.Skip();
			}
			else if (next.HasValue && (next.Value == DIExpr.cMinus) && (mSubRegisterSize == 0) && (value <= (uint64)int32.MaxValue + 1))
			{
				offset = -(int64)value;
				cursor.Skip();
				cursor.Skip();
			}
		}
		if (IsFrameRegister(registerInfo, register))
		{
			EmitOp(Dwarf.DW_OP_fbreg);
			EmitSigned(offset);
		}
		else
			AddBReg(number, offset);
		mRegisters.Clear();
		MaskSubRegister(cursor);
		return true;
	}

	public void SetEntryValueFlags(MachineLocation location)
	{
		mIsEntryValue = true;
		if (location.mIsIndirect)
			mIsIndirect = true;
	}

	public void SetLocation(MachineLocation location, MDNode expression)
	{
		if (location.mIsIndirect)
			SetMemoryLocationKind();
		if (DIExpr.IsEntryValue(expression))
			SetEntryValueFlags(location);
	}

	public void BeginEntryValueExpression(DIExpressionCursor cursor)
	{
		if (cursor.GetArg(0) != 1)
			Runtime.FatalError("only entry values of a single operation can be emitted");
		cursor.Skip();
		mSavedKind = mKind;
		mKind = .Register;
		mIsEntryValue = true;
		mIsEmittingEntryValue = true;
		EnableTemporaryBuffer();
	}

	void FinalizeEntryValue()
	{
		DisableTemporaryBuffer();
		EmitOp(mUnit.GetDwarf5OrGNULocationAtom(Dwarf.DW_OP_entry_value));
		EmitUnsigned((.)TemporaryBufferSize);
		CommitTemporaryBuffer();
		mIsEntryValue = false;
		mKind = mSavedKind;
		mIsEmittingEntryValue = false;
	}

	void CancelEntryValue()
	{
		DisableTemporaryBuffer();
		mKind = mSavedKind;
		mIsEmittingEntryValue = false;
	}

	uint64 GetOrCreateBaseType(uint64 bitSize, uint64 encoding)
	{
		let types = mUnit.mExprRefedBaseTypes;
		for (let type in types)
		{
			if ((type.mBitSize == bitSize) && (type.mEncoding == encoding))
				return (.)@type.Index;
		}
		types.Add(new .() { mBitSize = bitSize, mEncoding = encoding });
		return (.)types.Count - 1;
	}

	/// Emits what is left of an expression. insertArgument emits the location that DW_OP_LLVM_arg stands for, and may fail.
	public bool AddExpression(DIExpressionCursor cursor, delegate bool(int index, DIExpressionCursor cursor) insertArgument = null)
	{
		uint64? previousConvertSize = null;
		while (cursor.HasMore)
		{
			let op = cursor.Peek.Value;
			let numArgs = DIExpressionText.NumArgs(op);
			let arg0 = (numArgs > 0) ? cursor.GetArg(0) : 0;
			let arg1 = (numArgs > 1) ? cursor.GetArg(1) : 0;
			cursor.Skip();
			if ((op >= Dwarf.DW_OP_reg0) && (op <= Dwarf.DW_OP_reg31))
			{
				EmitOp(op);
				continue;
			}
			if ((op >= Dwarf.DW_OP_breg0) && (op <= Dwarf.DW_OP_breg31))
			{
				AddBReg((.)(op - Dwarf.DW_OP_breg0), (.)arg0);
				continue;
			}
			switch (op)
			{
			case DIExpr.cArg:
				if (insertArgument == null)
					Runtime.FatalError("DW_OP_LLVM_arg in an expression without arguments");
				if (!insertArgument((.)arg0, cursor))
				{
					mKind = .Unknown;
					return false;
				}
			case DIExpr.cFragment:
				// The offset has been taken care of by an empty piece. Pieces of registers may be there already.
				var size = arg1 &- (mOffsetInBits &- arg0);
				if (mSubRegisterSize != 0)
					size = Math.Min(size, (uint64)mSubRegisterSize);
				if (mKind == .Implicit)
					AddStackValue();
				AddOpPiece(size, (.)mSubRegisterOffset);
				mSubRegisterSize = 0;
				mSubRegisterOffset = 0;
				mKind = .Unknown;
				return true;
			case DIExpr.cExtractBitsSext, DIExpr.cExtractBitsZext:
				AddExtractBits(op == DIExpr.cExtractBitsSext, arg0, arg1);
			case Dwarf.DW_OP_plus_uconst:
				EmitOp(op);
				EmitUnsigned(arg0);
			case Dwarf.DW_OP_plus, Dwarf.DW_OP_minus, Dwarf.DW_OP_mul, Dwarf.DW_OP_div, Dwarf.DW_OP_mod, Dwarf.DW_OP_or, Dwarf.DW_OP_and,
				Dwarf.DW_OP_xor, Dwarf.DW_OP_shl, Dwarf.DW_OP_shr, Dwarf.DW_OP_shra, Dwarf.DW_OP_lit0, Dwarf.DW_OP_not, Dwarf.DW_OP_dup,
				Dwarf.DW_OP_push_object_address, Dwarf.DW_OP_over, Dwarf.DW_OP_rot, Dwarf.DW_OP_eq, Dwarf.DW_OP_ne, Dwarf.DW_OP_gt,
				Dwarf.DW_OP_ge, Dwarf.DW_OP_lt, Dwarf.DW_OP_le, Dwarf.DW_OP_neg, Dwarf.DW_OP_abs, Dwarf.DW_OP_swap, Dwarf.DW_OP_xderef:
				EmitOp(op);
			case Dwarf.DW_OP_deref:
				// A memory location dereferences by itself.
				if ((mKind != .Memory) && cursor.IsMemoryLocation)
					mKind = .Memory;
				else
					EmitOp(op);
			case Dwarf.DW_OP_constu:
				EmitConstu(arg0);
			case Dwarf.DW_OP_consts:
				EmitOp(op);
				EmitSigned((.)arg0);
			case DIExpr.cConvert:
				if ((mVersion >= 5) && mUnit.mDebug.mUseOpConvert)
				{
					EmitOp(Dwarf.DW_OP_convert);
					EmitBaseTypeRef(GetOrCreateBaseType(arg0, arg1));
				}
				else if (previousConvertSize.HasValue && (previousConvertSize.Value < arg0))
				{
					if (arg1 == Dwarf.DW_ATE_signed)
						EmitLegacySExt(previousConvertSize.Value);
					else if (arg1 == Dwarf.DW_ATE_unsigned)
						EmitLegacyZExt(previousConvertSize.Value);
					previousConvertSize = null;
				}
				else
					previousConvertSize = arg0;
			case Dwarf.DW_OP_stack_value:
				mKind = .Implicit;
			case Dwarf.DW_OP_deref_size:
				EmitOp(op);
				EmitData1((uint8)arg0);
			case DIExpr.cTagOffset:
				mTagOffset = (uint8)arg0;
			case Dwarf.DW_OP_regx:
				EmitOp(op);
				EmitUnsigned(arg0);
			case Dwarf.DW_OP_bregx:
				EmitOp(op);
				EmitUnsigned(arg0);
				EmitSigned((.)arg1);
			default:
				CodeGenError.Fatal(scope $"operation {(op == DIExpr.cImplicitPointer) ? "DW_OP_LLVM_implicit_pointer" : Dwarf.OperationName((.)op)} of a DIExpression cannot be emitted");
			}
		}
		if ((mKind == .Implicit) && !mIsParameterValue)
			AddStackValue();
		return true;
	}

	void AddExtractBits(bool isSigned, uint64 bitOffset, uint64 size)
	{
		uint64 derefSize = 0;
		const uint64 cPointerSize = 8;
		if (mKind == .Memory)
		{
			derefSize = (bitOffset + size + 7) / 8;
			if (derefSize == cPointerSize)
				EmitOp(Dwarf.DW_OP_deref);
			else
			{
				EmitOp(Dwarf.DW_OP_deref_size);
				EmitUnsigned(derefSize);
			}
		}
		if (!isSigned && (bitOffset == 0))
		{
			if (8 * derefSize != size)
			{
				EmitOp(Dwarf.DW_OP_constu);
				// As upstream computes it, in 32 bits
				EmitUnsigned(((uint32)1 << (int)(size & 31)) &- 1);
				EmitOp(Dwarf.DW_OP_and);
			}
		}
		else
		{
			let leftShift = cPointerSize * 8 - (size + bitOffset);
			let rightShift = leftShift + bitOffset;
			if (leftShift != 0)
			{
				EmitOp(Dwarf.DW_OP_constu);
				EmitUnsigned(leftShift);
				EmitOp(Dwarf.DW_OP_shl);
			}
			if (rightShift != 0)
			{
				EmitOp(Dwarf.DW_OP_constu);
				EmitUnsigned(rightShift);
				EmitOp(isSigned ? Dwarf.DW_OP_shra : Dwarf.DW_OP_shr);
			}
		}
		mKind = .Implicit;
	}

	/// Call this last. Emits a piece that is still missing.
	public void FinishExpression()
	{
		if ((mSubRegisterSize != 0) && (mSubRegisterOffset != 0))
			AddOpPiece((.)mSubRegisterSize, (.)mSubRegisterOffset);
	}

	/// Emits an empty piece up to the fragment that expression describes.
	public void AddFragmentOffset(MDNode expression)
	{
		if (expression == null)
			return;
		let fragment = DIExpr.GetFragment(expression);
		if (!fragment.HasValue)
			return;
		let offset = fragment.Value.mOffset;
		if (offset < mOffsetInBits)
			Runtime.FatalError("overlapping or duplicate fragments");
		if (offset > mOffsetInBits)
			AddOpPiece(offset - mOffsetInBits);
		mOffsetInBits = offset;
	}

	void EmitLegacySExt(uint64 fromBits)
	{
		// (((X >> (fromBits - 1)) * (~0)) << fromBits) | X
		EmitOp(Dwarf.DW_OP_dup);
		EmitOp(Dwarf.DW_OP_constu);
		EmitUnsigned(fromBits - 1);
		EmitOp(Dwarf.DW_OP_shr);
		EmitOp(Dwarf.DW_OP_lit0);
		EmitOp(Dwarf.DW_OP_not);
		EmitOp(Dwarf.DW_OP_mul);
		EmitOp(Dwarf.DW_OP_constu);
		EmitUnsigned(fromBits);
		EmitOp(Dwarf.DW_OP_shl);
		EmitOp(Dwarf.DW_OP_or);
	}

	void EmitLegacyZExt(uint64 fromBits)
	{
		// The mask is the shorter one if it takes less than five bytes.
		if (fromBits / 7 < 5)
		{
			EmitOp(Dwarf.DW_OP_constu);
			EmitUnsigned(((uint64)1 << (int)fromBits) - 1);
		}
		else
		{
			EmitOp(Dwarf.DW_OP_lit1);
			EmitOp(Dwarf.DW_OP_constu);
			EmitUnsigned(fromBits);
			EmitOp(Dwarf.DW_OP_shl);
			EmitOp(Dwarf.DW_OP_lit1);
			EmitOp(Dwarf.DW_OP_minus);
		}
		EmitOp(Dwarf.DW_OP_and);
	}
}

/// An expression that is the value of an attribute.
class DIEDwarfExpression : DwarfExpression
{
	AsmPrinter mPrinter;
	public DIEBlock mBlock;
	DIEBlock mBuffer = new .(true) ~ delete _;
	bool mIsBuffering;

	public this(AsmPrinter printer, DwarfCompileUnit unit, DIEBlock block) : base(printer.DwarfVersion, unit)
	{
		mPrinter = printer;
		mBlock = block;
	}

	DIEBlock Active => mIsBuffering ? mBuffer : mBlock;

	protected override void EmitOp(uint64 op, StringView comment) => mUnit.AddUInt(Active, Dwarf.DW_FORM_data1, op);
	protected override void EmitSigned(int64 value) => mUnit.AddUInt(Active, Dwarf.DW_FORM_sdata, (.)value);
	protected override void EmitUnsigned(uint64 value) => mUnit.AddUInt(Active, Dwarf.DW_FORM_udata, value);
	protected override void EmitData1(uint8 value) => mUnit.AddUInt(Active, Dwarf.DW_FORM_data1, value);
	protected override void EmitBaseTypeRef(uint64 index) =>
		Active.mValues.Add(.(0, Dwarf.DW_FORM_udata, .BaseTypeRef, index, mUnit));
	protected override void EnableTemporaryBuffer() => mIsBuffering = true;
	protected override void DisableTemporaryBuffer() => mIsBuffering = false;
	protected override int TemporaryBufferSize => mBuffer.ComputeSize(mPrinter.DwarfFormParams);

	protected override void CommitTemporaryBuffer()
	{
		mBlock.mValues.AddRange(mBuffer.mValues);
		mBuffer.mValues.Clear();
		mBuffer.mSize = 0;
	}

	protected override bool IsFrameRegister(TargetRegisterInfo registerInfo, Register register) =>
		register == Register(registerInfo.GetFrameRegister(mPrinter.mFunc));

	/// Completes the block and returns it.
	public DIEBlock Finish()
	{
		FinishExpression();
		return mBlock;
	}
}

/// Bytes with comments: a comment per byte if there are any.
class BufferByteStreamer
{
	public List<uint8> mBytes ~ delete _;
	/// The positions of indices of base types, which become references when the bytes are emitted.
	public List<int> mBaseTypeRefs = new .() ~ delete _;
	public List<String> mComments ~ DeleteContainerAndItems!(_);
	public readonly bool mHasComments;

	public this(bool hasComments)
	{
		mBytes = new .();
		mComments = new .();
		mHasComments = hasComments;
	}

	void AddComments(int count, StringView comment)
	{
		if (!mHasComments)
			return;
		mComments.Add(new .(comment));
		for (int i = 1; i < count; i++)
			mComments.Add(new .());
	}

	public void EmitInt8(uint8 value, StringView comment)
	{
		mBytes.Add(value);
		AddComments(1, comment);
	}

	public void EmitSLEB128(int64 value, StringView comment)
	{
		let start = mBytes.Count;
		LEB128.EncodeSLEB128(value, mBytes);
		AddComments(mBytes.Count - start, comment);
	}

	public void EmitULEB128(uint64 value, StringView comment, int padTo = 0)
	{
		let start = mBytes.Count;
		LEB128.EncodeULEB128(value, mBytes, padTo);
		AddComments(mBytes.Count - start, comment);
	}
}

/// An expression in a location list.
class DebugLocDwarfExpression : DwarfExpression
{
	BufferByteStreamer mOutput;
	BufferByteStreamer mBuffer ~ delete _;
	bool mIsBuffering;

	public this(int version, BufferByteStreamer output, DwarfCompileUnit unit) : base(version, unit)
	{
		mOutput = output;
	}

	BufferByteStreamer Active => mIsBuffering ? mBuffer : mOutput;

	protected override void EmitOp(uint64 op, StringView comment)
	{
		let name = Dwarf.OperationName((.)op);
		Active.EmitInt8((uint8)op, comment.IsEmpty ? name : scope $"{comment} {name}");
	}
	protected override void EmitSigned(int64 value) => Active.EmitSLEB128(value, value.ToString(.. scope .()));
	protected override void EmitUnsigned(uint64 value) => Active.EmitULEB128(value, value.ToString(.. scope .()));
	/// Upstream has the byte itself as the comment, as if it were a character.
	protected override void EmitData1(uint8 value) => Active.EmitInt8(value, StringView((char8*)&value, 1));

	protected override void EmitBaseTypeRef(uint64 index)
	{
		if (index >= (1 << 28))
			Runtime.FatalError("too many base types for the references of expressions");
		Active.mBaseTypeRefs.Add(Active.mBytes.Count);
		Active.EmitULEB128(index, index.ToString(.. scope .()), 4);
	}

	protected override void EnableTemporaryBuffer()
	{
		if (mBuffer == null)
			mBuffer = new .(mOutput.mHasComments);
		mIsBuffering = true;
	}
	protected override void DisableTemporaryBuffer() => mIsBuffering = false;
	protected override int TemporaryBufferSize => (mBuffer != null) ? mBuffer.mBytes.Count : 0;

	protected override void CommitTemporaryBuffer()
	{
		if (mBuffer == null)
			return;
		for (let position in mBuffer.mBaseTypeRefs)
			mOutput.mBaseTypeRefs.Add(mOutput.mBytes.Count + position);
		mBuffer.mBaseTypeRefs.Clear();
		for (let byte in mBuffer.mBytes)
			mOutput.EmitInt8(byte, mOutput.mHasComments ? mBuffer.mComments[@byte.Index] : "");
		mBuffer.mBytes.Clear();
		ClearAndDeleteItems!(mBuffer.mComments);
	}

	/// The frame register has no meaning here.
	protected override bool IsFrameRegister(TargetRegisterInfo registerInfo, Register register) => false;
}
