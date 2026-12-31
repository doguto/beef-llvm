// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/DebugInfo/DWARF/LowLevel/DWARFExpression.cpp and llvm/lib/DebugInfo/DWARF/DWARFExpressionPrinter.cpp
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;
using BeefLLVM.Support;

namespace BeefLLVM.DebugInfo;

/// Goes through the operations of an expression.
struct DWARFExpression
{
	/// How an operand is stored.
	public enum Encoding : uint8 { case None, U8, U16, U32, U64, S8, S16, S32, S64, ULEB, SLEB, Address, RefAddress, Block, BaseType, SubOperation, WasmLocation; }

	public struct Operation
	{
		public uint8 mCode;
		public bool mIsError;
		public uint64 mEnd;
		public int mCount;
		public Encoding[3] mEncodings;
		public uint64[3] mOperands;
		public uint64[3] mOperandEnds;

		/// The number of the operation after DW_OP_LLVM_user, or -1.
		public int64 SubCode => ((mCount > 0) && (mEncodings[0] == .SubOperation)) ? (uint32)mOperands[0] : -1;

		void SetShape(params Span<Encoding> encodings) mut
		{
			mCount = encodings.Length;
			for (int i < encodings.Length)
				mEncodings[i] = encodings[i];
		}

		bool Describe() mut
		{
			switch (mCode)
			{
			case Dwarf.DW_OP_addr: SetShape(.Address);
			case Dwarf.DW_OP_const1u, Dwarf.DW_OP_pick, Dwarf.DW_OP_deref_size, Dwarf.DW_OP_xderef_size: SetShape(.U8);
			case Dwarf.DW_OP_const1s: SetShape(.S8);
			case Dwarf.DW_OP_const2u, Dwarf.DW_OP_call2: SetShape(.U16);
			case Dwarf.DW_OP_const2s, Dwarf.DW_OP_bra, Dwarf.DW_OP_skip: SetShape(.S16);
			case Dwarf.DW_OP_const4u, Dwarf.DW_OP_call4: SetShape(.U32);
			case Dwarf.DW_OP_const4s: SetShape(.S32);
			case Dwarf.DW_OP_const8u: SetShape(.U64);
			case Dwarf.DW_OP_const8s: SetShape(.S64);
			case Dwarf.DW_OP_constu, Dwarf.DW_OP_plus_uconst, Dwarf.DW_OP_regx, Dwarf.DW_OP_piece, Dwarf.DW_OP_addrx, Dwarf.DW_OP_constx,
				Dwarf.DW_OP_entry_value, Dwarf.DW_OP_GNU_addr_index, Dwarf.DW_OP_GNU_const_index, Dwarf.DW_OP_GNU_entry_value:
				SetShape(.ULEB);
			case Dwarf.DW_OP_consts, Dwarf.DW_OP_fbreg: SetShape(.SLEB);
			case Dwarf.DW_OP_bregx: SetShape(.ULEB, .SLEB);
			case Dwarf.DW_OP_bit_piece: SetShape(.ULEB, .ULEB);
			case Dwarf.DW_OP_call_ref: SetShape(.RefAddress);
			case Dwarf.DW_OP_implicit_value: SetShape(.ULEB, .Block);
			case Dwarf.DW_OP_implicit_pointer, Dwarf.DW_OP_GNU_implicit_pointer: SetShape(.RefAddress, .SLEB);
			case Dwarf.DW_OP_convert: SetShape(.BaseType);
			case Dwarf.DW_OP_regval_type: SetShape(.ULEB, .BaseType);
			case Dwarf.DW_OP_WASM_location: SetShape(.ULEB, .WasmLocation);
			case Dwarf.DW_OP_LLVM_user: SetShape(.SubOperation);
			case Dwarf.DW_OP_deref, Dwarf.DW_OP_dup, Dwarf.DW_OP_drop, Dwarf.DW_OP_over, Dwarf.DW_OP_swap, Dwarf.DW_OP_rot, Dwarf.DW_OP_xderef,
				Dwarf.DW_OP_abs, Dwarf.DW_OP_and, Dwarf.DW_OP_div, Dwarf.DW_OP_minus, Dwarf.DW_OP_mod, Dwarf.DW_OP_mul, Dwarf.DW_OP_neg,
				Dwarf.DW_OP_not, Dwarf.DW_OP_or, Dwarf.DW_OP_plus, Dwarf.DW_OP_shl, Dwarf.DW_OP_shr, Dwarf.DW_OP_shra, Dwarf.DW_OP_xor,
				Dwarf.DW_OP_eq, Dwarf.DW_OP_ge, Dwarf.DW_OP_gt, Dwarf.DW_OP_le, Dwarf.DW_OP_lt, Dwarf.DW_OP_ne, Dwarf.DW_OP_nop,
				Dwarf.DW_OP_push_object_address, Dwarf.DW_OP_form_tls_address, Dwarf.DW_OP_call_frame_cfa, Dwarf.DW_OP_stack_value,
				Dwarf.DW_OP_GNU_push_tls_address:
				SetShape();
			default:
				if ((mCode >= Dwarf.DW_OP_lit0) && (mCode <= Dwarf.DW_OP_reg31))
					SetShape();
				else if ((mCode >= Dwarf.DW_OP_breg0) && (mCode <= Dwarf.DW_OP_breg31))
					SetShape(.SLEB);
				else
				{
					SetShape();
					return false;
				}
			}
			return true;
		}

		bool DescribeSubOperation(uint32 code) mut
		{
			switch (code)
			{
			case Dwarf.DW_OP_LLVM_USER_nop, Dwarf.DW_OP_LLVM_USER_form_aspace_address, Dwarf.DW_OP_LLVM_USER_push_lane, Dwarf.DW_OP_LLVM_USER_offset,
				Dwarf.DW_OP_LLVM_USER_bit_offset, Dwarf.DW_OP_LLVM_USER_undefined, Dwarf.DW_OP_LLVM_USER_piece_end:
				SetShape(.SubOperation);
			case Dwarf.DW_OP_LLVM_USER_offset_uconst, Dwarf.DW_OP_LLVM_USER_call_frame_entry_reg: SetShape(.SubOperation, .ULEB);
			case Dwarf.DW_OP_LLVM_USER_aspace_bregx, Dwarf.DW_OP_LLVM_USER_extend, Dwarf.DW_OP_LLVM_USER_select_bit_piece: SetShape(.SubOperation, .ULEB, .ULEB);
			default:
				SetShape();
				return false;
			}
			return true;
		}

		/// False if the operation is unknown. offsetSize is zero if it is not known.
		public bool Extract(DataExtractor data, int addressSize, int offsetSize, uint64 start) mut
		{
			var offset = start;
			mEnd = start;
			mCode = data.U8(ref offset);
			if (!Describe())
				return false;
			for (int i = 0; i < mCount; i++)
			{
				uint64 value;
				switch (mEncodings[i])
				{
				case .SubOperation:
					value = data.ULEB128(ref offset);
					mOperands[i] = value;
					if (!DescribeSubOperation((.)value))
						return false;
				case .U8: value = data.U8(ref offset);
				case .U16: value = data.U16(ref offset);
				case .U32: value = data.U32(ref offset);
				case .U64, .S64: value = data.U64(ref offset);
				case .S8: value = (.)data.Signed(ref offset, 1);
				case .S16: value = (.)data.Signed(ref offset, 2);
				case .S32: value = (.)data.Signed(ref offset, 4);
				case .Address: value = data.Unsigned(ref offset, addressSize);
				case .RefAddress:
					if (offsetSize == 0)
						return false;
					value = data.Unsigned(ref offset, offsetSize);
				case .ULEB, .BaseType: value = data.ULEB128(ref offset);
				case .SLEB: value = (.)data.SLEB128(ref offset);
				case .WasmLocation:
					switch (mOperands[0])
					{
					case 0, 1, 2, 4: value = data.ULEB128(ref offset);
					case 3: value = data.U32(ref offset);
					default: return false;
					}
				case .Block:
					value = offset;
					offset &+= mOperands[i - 1];
				case .None: return false;
				}
				mOperands[i] = value;
				mOperandEnds[i] = offset;
			}
			mEnd = offset;
			return true;
		}
	}

	public DataExtractor mData;
	public int mAddressSize, mOffsetSize;
	public uint64 mOffset;
	public Operation mOperation;

	/// Starts at the first operation.
	public this(DataExtractor data, int addressSize, int offsetSize = 0)
	{
		mData = data;
		mAddressSize = addressSize;
		mOffsetSize = offsetSize;
		mOffset = 0;
		mOperation = default;
		Read();
	}

	public bool IsAtEnd => mOffset == mData.Size;

	void Read() mut
	{
		mOperation.mIsError = (mOffset >= mData.Size) || !mOperation.Extract(mData, mAddressSize, mOffsetSize, mOffset);
	}

	public void Next() mut
	{
		mOffset = mOperation.mIsError ? mData.Size : mOperation.mEnd;
		Read();
	}

	/// Goes to the place that is a number of bytes after the current operation.
	public void Skip(uint64 count) mut
	{
		mOffset = mOperation.mEnd &+ count;
		Read();
	}

	static void DumpBaseType(DWARFUnit unit, OutStream stream, DIDumpOptions options, uint64 offset)
	{
		if (unit == null)
		{
			stream.Write(" <base_type ref: ").Hex(offset).Write('>');
			return;
		}
		let entry = unit.EntryForOffset(unit.mOffset &+ offset);
		if (!entry.IsValid || (entry.Tag != Dwarf.DW_TAG_base_type))
		{
			stream.Write(" <invalid base_type ref: ").Hex(offset).Write('>');
			return;
		}
		stream.Write(" (");
		if (options.mVerbose)
			stream.Hex(offset, 10).Write(" -> ");
		stream.Hex(unit.mOffset + offset, 10).Write(')');
		let name = DWARFFormValue.ToString(entry.Find(Dwarf.DW_AT_name));
		if (name.Ptr != null)
			stream.Write(" \"").Write(name).Write('"');
	}

	static bool HasRegister(Operation operation)
	{
		let code = operation.mCode;
		if (((code >= Dwarf.DW_OP_reg0) && (code <= Dwarf.DW_OP_breg31)) || (code == Dwarf.DW_OP_bregx) || (code == Dwarf.DW_OP_regx) || (code == Dwarf.DW_OP_regval_type))
			return true;
		let subCode = operation.SubCode;
		return (subCode == Dwarf.DW_OP_LLVM_USER_call_frame_entry_reg) || (subCode == Dwarf.DW_OP_LLVM_USER_aspace_bregx);
	}

	/// Writes a register by its name. False if it has none.
	static bool DumpRegister(DWARFUnit unit, OutStream stream, DIDumpOptions options, Operation operation)
	{
		if (options.mRegisterNames == null)
			return false;
		let code = operation.mCode;
		let subCode = operation.SubCode;
		uint64 number;
		int next = (subCode >= 0) ? 1 : 0;
		if ((subCode >= 0) || (code == Dwarf.DW_OP_bregx) || (code == Dwarf.DW_OP_regx) || (code == Dwarf.DW_OP_regval_type))
			number = operation.mOperands[next++];
		else if (code >= Dwarf.DW_OP_breg0)
			number = code - Dwarf.DW_OP_breg0;
		else
			number = code - Dwarf.DW_OP_reg0;
		let name = options.mRegisterNames(number, options.mIsEH);
		if (name.IsEmpty)
			return false;
		stream.Write(' ').Write(name);
		if (((code >= Dwarf.DW_OP_breg0) && (code <= Dwarf.DW_OP_breg31)) || (code == Dwarf.DW_OP_bregx) || (subCode == Dwarf.DW_OP_LLVM_USER_aspace_bregx))
			DumpSigned(stream, (.)operation.mOperands[next]);
		if (code == Dwarf.DW_OP_regval_type)
			DumpBaseType(unit, stream, options, operation.mOperands[1]);
		return true;
	}

	/// With a sign in any case.
	static void DumpSigned(OutStream stream, int64 value)
	{
		if (value >= 0)
			stream.Write('+');
		stream.SDec(value);
	}

	/// False if the rest of the expression cannot be decoded.
	bool DumpOperation(OutStream stream, DIDumpOptions options, DWARFUnit unit)
	{
		let operation = mOperation;
		let code = operation.mCode;
		if (operation.mIsError)
		{
			if (!options.mRegistersOnly)
				stream.Write("<decoding error>");
			return false;
		}
		if (options.mRegistersOnly)
		{
			if (HasRegister(operation) && DumpRegister(unit, stream, options, operation))
				return true;
			if (code == Dwarf.DW_OP_constu)
				stream.Dec(operation.mOperands[0]);
			else if (code == Dwarf.DW_OP_consts)
				stream.SDec((.)operation.mOperands[0]);
			else if ((code >= Dwarf.DW_OP_lit0) && (code <= Dwarf.DW_OP_lit31))
				stream.Dec(code - Dwarf.DW_OP_lit0);
			return true;
		}
		stream.Write(Dwarf.OperationName(code));
		if (operation.SubCode >= 0)
			stream.Write(' ').Write(Dwarf.Name(DwarfNames.cUserOperation, (.)operation.SubCode));
		if (HasRegister(operation) && DumpRegister(unit, stream, options, operation))
			return true;
		for (int i < operation.mCount)
		{
			let value = operation.mOperands[i];
			switch (operation.mEncodings[i])
			{
			case .SubOperation:
			case .BaseType:
				if ((unit == null) || ((code == Dwarf.DW_OP_convert) && (value == 0)))
					stream.Write(' ').Hex(value);
				else
					DumpBaseType(unit, stream, options, value);
			case .Block:
				for (uint64 at < operation.mOperands[i - 1])
				{
					if (value + at >= mData.Size)
						break;
					stream.Write(' ').Hex(mData.mData[(int)(value + at)], 4);
				}
			case .S8, .S16, .S32, .S64, .SLEB:
				stream.Write(' ');
				DumpSigned(stream, (.)value);
			default:
				if ((code != Dwarf.DW_OP_entry_value) && (code != Dwarf.DW_OP_GNU_entry_value))
					stream.Write(' ').Hex(value);
			}
		}
		return true;
	}

	/// Writes all operations. The unit may be null.
	public void Dump(OutStream stream, DIDumpOptions options, DWARFUnit unit, bool isEH = false) mut
	{
		var options;
		options.mIsEH = isEH;
		uint32 entryValueSize = 0;
		uint64 entryValueStart = 0;
		if (mData.mData.IsEmpty)
			stream.Write("<empty>");
		for (; !IsAtEnd; Next())
		{
			if (!DumpOperation(stream, options, unit) && !options.mRegistersOnly)
			{
				for (var at = mOperation.mEnd; at < mData.Size; at++)
					stream.Write(' ').HexDigits(mData.mData[(int)at], 2);
				return;
			}
			if (options.mRegistersOnly)
				continue;
			let code = mOperation.mCode;
			if ((code == Dwarf.DW_OP_entry_value) || (code == Dwarf.DW_OP_GNU_entry_value))
			{
				stream.Write('(');
				entryValueSize = (.)mOperation.mOperands[0];
				entryValueStart = mOperation.mEnd;
				continue;
			}
			if (entryValueSize != 0)
			{
				entryValueSize &-= (uint32)(mOperation.mEnd - entryValueStart);
				if (entryValueSize == 0)
					stream.Write(')');
			}
			if (mOperation.mEnd < mData.Size)
				stream.Write(", ");
		}
	}
}
