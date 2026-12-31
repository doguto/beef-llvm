// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/DebugInfo/DWARF/DWARFDebugFrame.cpp, llvm/lib/DebugInfo/DWARF/LowLevel/DWARFCFIProgram.cpp,
// llvm/lib/DebugInfo/DWARF/DWARFCFIPrinter.cpp, llvm/lib/DebugInfo/DWARF/LowLevel/DWARFUnwindTable.cpp
// and llvm/lib/DebugInfo/DWARF/DWARFUnwindTablePrinter.cpp
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;
using BeefLLVM.Support;

namespace BeefLLVM.DebugInfo;

/// The instructions that say how registers of the caller are found.
class DWARFCFIProgram
{
	public enum OperandKind
	{
		case None, Address, Offset, FactoredCodeOffset, SignedFactDataOffset, UnsignedFactDataOffset, Register, AddressSpace, Expression;
	}

	public struct Instruction
	{
		public uint8 mOpcode;
		public uint8 mCount;
		public uint64[3] mOperands;
		public Span<uint8> mExpression;

		public this(uint8 opcode, params Span<uint64> operands)
		{
			mOpcode = opcode;
			mCount = (.)operands.Length;
			mOperands = default;
			for (int i < operands.Length)
				mOperands[i] = operands[i];
			mExpression = default;
		}
	}

	public uint64 mCodeAlign;
	public int64 mDataAlign;
	public StringView mArch;
	public List<Instruction> mInstructions = new .() ~ delete _;
	/// How expressions are read.
	bool mIsLE;
	uint8 mAddressSize;

	public this(uint64 codeAlign, int64 dataAlign, StringView arch)
	{
		mCodeAlign = codeAlign;
		mDataAlign = dataAlign;
		mArch = arch;
	}

	public Result<void, StringView> Parse(DWARFDataExtractor data, ref uint64 offset, uint64 end, TextArena text)
	{
		mIsLE = data.mIsLE;
		mAddressSize = data.mAddressSize;
		var c = DataExtractor.Cursor(offset);
		while (!c.HasFailed && (c.mOffset < end))
		{
			let opcode = (uint8)data.Relocated(ref c, 1);
			if (c.HasFailed)
				break;
			let primary = opcode & 0xC0;
			if (primary != 0)
			{
				let operand = (uint64)(opcode & 0x3F);
				if (primary == Dwarf.DW_CFA_offset)
					mInstructions.Add(.(primary, operand, data.ULEB128(ref c)));
				else
					mInstructions.Add(.(primary, operand));
				continue;
			}
			switch (opcode)
			{
			case Dwarf.DW_CFA_nop, Dwarf.DW_CFA_remember_state, Dwarf.DW_CFA_restore_state, Dwarf.DW_CFA_GNU_window_save, Dwarf.DW_CFA_AARCH64_negate_ra_state_with_pc:
				mInstructions.Add(.(opcode));
			case Dwarf.DW_CFA_set_loc: mInstructions.Add(.(opcode, data.RelocatedAddress(ref c)));
			case Dwarf.DW_CFA_advance_loc1: mInstructions.Add(.(opcode, data.Relocated(ref c, 1)));
			case Dwarf.DW_CFA_advance_loc2: mInstructions.Add(.(opcode, data.Relocated(ref c, 2)));
			case Dwarf.DW_CFA_advance_loc4: mInstructions.Add(.(opcode, data.Relocated(ref c, 4)));
			case Dwarf.DW_CFA_restore_extended, Dwarf.DW_CFA_undefined, Dwarf.DW_CFA_same_value, Dwarf.DW_CFA_def_cfa_register, Dwarf.DW_CFA_def_cfa_offset,
				Dwarf.DW_CFA_GNU_args_size:
				mInstructions.Add(.(opcode, data.ULEB128(ref c)));
			case Dwarf.DW_CFA_def_cfa_offset_sf: mInstructions.Add(.(opcode, (uint64)data.SLEB128(ref c)));
			case Dwarf.DW_CFA_LLVM_def_aspace_cfa, Dwarf.DW_CFA_LLVM_def_aspace_cfa_sf:
				let register = data.ULEB128(ref c);
				let cfaOffset = (opcode == Dwarf.DW_CFA_LLVM_def_aspace_cfa) ? data.ULEB128(ref c) : (uint64)data.SLEB128(ref c);
				mInstructions.Add(.(opcode, register, cfaOffset, data.ULEB128(ref c)));
			case Dwarf.DW_CFA_offset_extended, Dwarf.DW_CFA_register, Dwarf.DW_CFA_def_cfa, Dwarf.DW_CFA_val_offset:
				let first = data.ULEB128(ref c);
				mInstructions.Add(.(opcode, first, data.ULEB128(ref c)));
			case Dwarf.DW_CFA_offset_extended_sf, Dwarf.DW_CFA_def_cfa_sf, Dwarf.DW_CFA_val_offset_sf:
				let first = data.ULEB128(ref c);
				mInstructions.Add(.(opcode, first, (uint64)data.SLEB128(ref c)));
			case Dwarf.DW_CFA_def_cfa_expression:
				var instruction = Instruction(opcode, 0);
				instruction.mExpression = data.Bytes(ref c, data.ULEB128(ref c));
				mInstructions.Add(instruction);
			case Dwarf.DW_CFA_expression, Dwarf.DW_CFA_val_expression:
				var instruction = Instruction(opcode, data.ULEB128(ref c), 0);
				instruction.mExpression = data.Bytes(ref c, data.ULEB128(ref c));
				mInstructions.Add(instruction);
			default: return .Err(text.Format("invalid extended CFI opcode 0x{0:x}", opcode));
			}
		}
		if (c.HasFailed)
			return .Err(text.Format("{}", c.mError));
		offset = c.mOffset;
		return .Ok;
	}

	public static OperandKind KindOf(uint8 opcode, int operand)
	{
		OperandKind Pick(OperandKind first, OperandKind second = .None, OperandKind third = .None)
		{
			switch (operand)
			{
			case 0: return first;
			case 1: return second;
			default: return third;
			}
		}
		switch (opcode)
		{
		case Dwarf.DW_CFA_set_loc: return Pick(.Address);
		case Dwarf.DW_CFA_advance_loc, Dwarf.DW_CFA_advance_loc1, Dwarf.DW_CFA_advance_loc2, Dwarf.DW_CFA_advance_loc4: return Pick(.FactoredCodeOffset);
		case Dwarf.DW_CFA_def_cfa: return Pick(.Register, .Offset);
		case Dwarf.DW_CFA_def_cfa_sf: return Pick(.Register, .SignedFactDataOffset);
		case Dwarf.DW_CFA_def_cfa_register, Dwarf.DW_CFA_undefined, Dwarf.DW_CFA_same_value, Dwarf.DW_CFA_restore, Dwarf.DW_CFA_restore_extended:
			return Pick(.Register);
		case Dwarf.DW_CFA_LLVM_def_aspace_cfa: return Pick(.Register, .Offset, .AddressSpace);
		case Dwarf.DW_CFA_LLVM_def_aspace_cfa_sf: return Pick(.Register, .SignedFactDataOffset, .AddressSpace);
		case Dwarf.DW_CFA_def_cfa_offset, Dwarf.DW_CFA_GNU_args_size: return Pick(.Offset);
		case Dwarf.DW_CFA_def_cfa_offset_sf: return Pick(.SignedFactDataOffset);
		case Dwarf.DW_CFA_def_cfa_expression: return Pick(.Expression);
		case Dwarf.DW_CFA_offset, Dwarf.DW_CFA_offset_extended, Dwarf.DW_CFA_val_offset: return Pick(.Register, .UnsignedFactDataOffset);
		case Dwarf.DW_CFA_offset_extended_sf, Dwarf.DW_CFA_val_offset_sf: return Pick(.Register, .SignedFactDataOffset);
		case Dwarf.DW_CFA_register: return Pick(.Register, .Register);
		case Dwarf.DW_CFA_expression, Dwarf.DW_CFA_val_expression: return Pick(.Register, .Expression);
		default: return .None;
		}
	}

	/// The value of an operand of any kind but an expression, multiplied by what belongs to it.
	public Result<uint64, StringView> Operand(Instruction instruction, int index, TextArena text)
	{
		let value = instruction.mOperands[index];
		switch (KindOf(instruction.mOpcode, index))
		{
		case .FactoredCodeOffset:
			if (mCodeAlign == 0)
				return .Err(text.Format("op[{}] has type OT_FactoredCodeOffset but code alignment is zero", index));
			return value &* mCodeAlign;
		case .SignedFactDataOffset:
			if (mDataAlign == 0)
				return .Err(text.Format("op[{}] has type OT_SignedFactDataOffset but data alignment is zero", index));
			return value &* (uint64)mDataAlign;
		case .UnsignedFactDataOffset:
			if (mDataAlign == 0)
				return .Err(text.Format("op[{}] has type OT_UnsignedFactDataOffset but data alignment is zero", index));
			return value &* (uint64)mDataAlign;
		default: return value;
		}
	}

	public static void DumpRegister(OutStream stream, DIDumpOptions options, uint64 number)
	{
		let name = (options.mRegisterNames != null) ? options.mRegisterNames((uint32)number, options.mIsEH) : "";
		if (name.IsEmpty)
			stream.Write("reg").Dec((uint32)number);
		else
			stream.Write(name);
	}

	public void DumpExpression(OutStream stream, DIDumpOptions options, Span<uint8> bytes)
	{
		var expression = DWARFExpression(DataExtractor(bytes, mIsLE, mAddressSize), mAddressSize);
		expression.Dump(stream, options, null);
	}

	public void Dump(OutStream stream, DIDumpOptions options, uint64? start = null, int indent = 1)
	{
		var address = start;
		for (let instruction in mInstructions)
		{
			stream.Indent(indent * 2).Write(Dwarf.CallFrameName(instruction.mOpcode, mArch)).Write(':');
			for (int i < instruction.mCount)
			{
				let value = instruction.mOperands[i];
				switch (KindOf(instruction.mOpcode, i))
				{
				case .None:
				case .Address:
					stream.Write(' ').HexDigits(value);
					address = value;
				case .Offset:
					stream.Write(((int64)value >= 0) ? " +" : " ").SDec((.)value);
				case .FactoredCodeOffset:
					stream.Write(' ').SDec((.)(value &* ((mCodeAlign == 0) ? 1 : mCodeAlign)));
					if (mCodeAlign == 0)
						stream.Write("*code_alignment_factor");
					else if (address != null)
					{
						address = address.Value &+ value &* mCodeAlign;
						stream.Write(" to ").Hex(address.Value);
					}
				case .SignedFactDataOffset, .UnsignedFactDataOffset:
					stream.Write(' ').SDec((int64)value &* ((mDataAlign == 0) ? 1 : mDataAlign));
					if (mDataAlign == 0)
						stream.Write("*data_alignment_factor");
				case .Register:
					stream.Write(' ');
					DumpRegister(stream, options, value);
				case .AddressSpace: stream.Write(" in addrspace").SDec((.)value);
				case .Expression:
					stream.Write(' ');
					DumpExpression(stream, options, instruction.mExpression);
				}
			}
			stream.Write('\n');
		}
	}
}

/// Where a register of the caller, or the frame address, is.
struct DWARFUnwindLocation
{
	public enum Kind { case Unspecified, Undefined, Same, CFAPlusOffset, RegPlusOffset, DWARFExpr, Constant; }

	public Kind mKind;
	public uint32 mRegister;
	public int32 mOffset;
	public uint32? mAddressSpace;
	public Span<uint8> mExpression;
	/// Whether the value is in memory there.
	public bool mIsDereferenced;

	public this(Kind kind, int32 offset = 0, bool isDereferenced = false, uint32 register = 0, uint32? addressSpace = null)
	{
		mKind = kind;
		mRegister = register;
		mOffset = offset;
		mAddressSpace = addressSpace;
		mExpression = default;
		mIsDereferenced = isDereferenced;
	}

	public this(Span<uint8> expression, bool isDereferenced) : this(.DWARFExpr, 0, isDereferenced)
	{
		mExpression = expression;
	}

	public void Dump(OutStream stream, DIDumpOptions options, DWARFCFIProgram program)
	{
		if (mIsDereferenced)
			stream.Write('[');
		switch (mKind)
		{
		case .Unspecified: stream.Write("unspecified");
		case .Undefined: stream.Write("undefined");
		case .Same: stream.Write("same");
		case .CFAPlusOffset:
			stream.Write("CFA");
			if (mOffset != 0)
				stream.Write((mOffset > 0) ? "+" : "").SDec(mOffset);
		case .RegPlusOffset:
			DWARFCFIProgram.DumpRegister(stream, options, mRegister);
			if ((mOffset != 0) || (mAddressSpace != null))
			{
				stream.Write((mOffset >= 0) ? "+" : "").SDec(mOffset);
				if (mAddressSpace != null)
					stream.Write(" in addrspace").Dec(mAddressSpace.Value);
			}
		case .DWARFExpr: program.DumpExpression(stream, options, mExpression);
		case .Constant: stream.SDec(mOffset);
		}
		if (mIsDereferenced)
			stream.Write(']');
	}
}

/// What is known at one address.
class DWARFUnwindRow
{
	public uint64 mAddress;
	public bool mHasAddress;
	public DWARFUnwindLocation mCFA = .(.Unspecified);
	/// Sorted by the number of the register.
	public List<(uint32 register, DWARFUnwindLocation location)> mRegisters = new .() ~ delete _;

	public bool IsEmpty => mRegisters.IsEmpty && (mCFA.mKind == .Unspecified);

	static int Place(List<(uint32 register, DWARFUnwindLocation location)> list, uint32 register)
	{
		int low = 0;
		int high = list.Count;
		while (low < high)
		{
			let middle = (low + high) / 2;
			if (list[middle].register < register)
				low = middle + 1;
			else
				high = middle;
		}
		return low;
	}

	public static DWARFUnwindLocation? Find(List<(uint32 register, DWARFUnwindLocation location)> list, uint32 register)
	{
		let place = Place(list, register);
		return ((place < list.Count) && (list[place].register == register)) ? list[place].location : null;
	}

	/// Without a location the register is removed.
	public void Set(uint32 register, DWARFUnwindLocation? location)
	{
		let place = Place(mRegisters, register);
		let isKnown = (place < mRegisters.Count) && (mRegisters[place].register == register);
		if (location == null)
		{
			if (isKnown)
				mRegisters.RemoveAt(place);
		}
		else if (isKnown)
			mRegisters[place].location = location.Value;
		else
			mRegisters.Insert(place, (register, location.Value));
	}

	public void Dump(OutStream stream, DIDumpOptions options, DWARFCFIProgram program)
	{
		stream.Write("  ");
		if (mHasAddress)
			stream.Hex(mAddress).Write(": ");
		stream.Write("CFA=");
		mCFA.Dump(stream, options, program);
		for (let row in mRegisters)
		{
			stream.Write((@row.Index == 0) ? ": " : ", ");
			DWARFCFIProgram.DumpRegister(stream, options, row.register);
			stream.Write('=');
			row.location.Dump(stream, options, program);
		}
		stream.Write('\n');
	}
}

extension DWARFCFIProgram
{
	public delegate void RowVisitor(DWARFUnwindRow row);

	/// The number that AArch64 uses for whether the return address is signed.
	const uint32 cRAState = 34;

	/// Runs the program, and visits rows when they are complete. The last one stays in row.
	/// Registers can be restored to what they are in initial, which is null for a program that this can not be in.
	public Result<void, StringView> Run(DWARFUnwindRow row, List<(uint32 register, DWARFUnwindLocation location)> initial, TextArena text, RowVisitor visit)
	{
		let states = scope List<(DWARFUnwindLocation cfa, List<(uint32 register, DWARFUnwindLocation location)> registers)>();
		defer { for (let state in states) delete state.registers; }

		for (let instruction in mInstructions)
		{
			let opcode = instruction.mOpcode;
			StringView name = Dwarf.CallFrameName(opcode, mArch);
			let register = (uint32)instruction.mOperands[0];
			switch (opcode)
			{
			case Dwarf.DW_CFA_set_loc:
				let address = instruction.mOperands[0];
				if (address <= row.mAddress)
					return .Err(text.Format("{0} with adrress 0x{1:x} which must be greater than the current row address 0x{2:x}", name, address, row.mAddress));
				visit(row);
				row.mAddress = address;
				row.mHasAddress = true;

			case Dwarf.DW_CFA_advance_loc, Dwarf.DW_CFA_advance_loc1, Dwarf.DW_CFA_advance_loc2, Dwarf.DW_CFA_advance_loc4:
				visit(row);
				row.mAddress &+= Try!(Operand(instruction, 0, text));

			case Dwarf.DW_CFA_restore, Dwarf.DW_CFA_restore_extended:
				if (initial == null)
					return .Err(text.Format("{} encountered while parsing a CIE", name));
				row.Set(register, DWARFUnwindRow.Find(initial, register));

			case Dwarf.DW_CFA_offset, Dwarf.DW_CFA_offset_extended, Dwarf.DW_CFA_offset_extended_sf:
				row.Set(register, DWARFUnwindLocation(.CFAPlusOffset, (int32)Try!(Operand(instruction, 1, text)), true));

			case Dwarf.DW_CFA_val_offset, Dwarf.DW_CFA_val_offset_sf:
				row.Set(register, DWARFUnwindLocation(.CFAPlusOffset, (int32)Try!(Operand(instruction, 1, text))));

			case Dwarf.DW_CFA_remember_state:
				let copy = new List<(uint32 register, DWARFUnwindLocation location)>();
				copy.AddRange(row.mRegisters);
				states.Add((row.mCFA, copy));

			case Dwarf.DW_CFA_restore_state:
				if (states.IsEmpty)
					return .Err("DW_CFA_restore_state without a matching previous DW_CFA_remember_state");
				let state = states.PopBack();
				row.mCFA = state.cfa;
				delete row.mRegisters;
				row.mRegisters = state.registers;

			case Dwarf.DW_CFA_GNU_window_save:
				switch (mArch)
				{
				case "aarch64", "aarch64_be", "aarch64_32":
					var state = DWARFUnwindRow.Find(row.mRegisters, cRAState) ?? .(.Constant, 0);
					if (state.mKind != .Constant)
						return .Err(text.Format("{} encountered when existing rule for this register is not a constant", name));
					state.mOffset ^= 1;
					row.Set(cRAState, state);
				case "sparc", "sparcv9", "sparcel":
					for (uint32 i < 16)
						row.Set(16 + i, DWARFUnwindLocation(.CFAPlusOffset, (.)i * 8, true));
				default: return .Err(text.Format("DW_CFA opcode 0x{0:x} is not supported for architecture {1}", opcode, mArch));
				}

			case Dwarf.DW_CFA_AARCH64_negate_ra_state_with_pc:
				let state = DWARFUnwindRow.Find(row.mRegisters, cRAState);
				if (state == null)
					row.Set(cRAState, DWARFUnwindLocation(.Constant, 3));
				else if (state.Value.mKind != .Constant)
					return .Err(text.Format("{} encountered when existing rule for this register is not a constant", name));
				// Upstream changes only a copy of a constant that is there already.

			case Dwarf.DW_CFA_undefined: row.Set(register, DWARFUnwindLocation(.Undefined));
			case Dwarf.DW_CFA_same_value: row.Set(register, DWARFUnwindLocation(.Same));
			case Dwarf.DW_CFA_register: row.Set(register, DWARFUnwindLocation(.RegPlusOffset, 0, false, (.)instruction.mOperands[1]));
			case Dwarf.DW_CFA_expression: row.Set(register, DWARFUnwindLocation(instruction.mExpression, true));
			case Dwarf.DW_CFA_val_expression: row.Set(register, DWARFUnwindLocation(instruction.mExpression, false));

			case Dwarf.DW_CFA_def_cfa_register:
				if (row.mCFA.mKind == .RegPlusOffset)
					row.mCFA.mRegister = register;
				else
					row.mCFA = .(.RegPlusOffset, 0, false, register);

			case Dwarf.DW_CFA_def_cfa_offset, Dwarf.DW_CFA_def_cfa_offset_sf:
				let offset = (int32)Try!(Operand(instruction, 0, text));
				if (row.mCFA.mKind != .RegPlusOffset)
					return .Err(text.Format("{} found when CFA rule was not RegPlusOffset", name));
				row.mCFA.mOffset = offset;

			case Dwarf.DW_CFA_def_cfa, Dwarf.DW_CFA_def_cfa_sf:
				row.mCFA = .(.RegPlusOffset, (int32)Try!(Operand(instruction, 1, text)), false, register);

			case Dwarf.DW_CFA_LLVM_def_aspace_cfa, Dwarf.DW_CFA_LLVM_def_aspace_cfa_sf:
				row.mCFA = .(.RegPlusOffset, (int32)Try!(Operand(instruction, 1, text)), false, register, (uint32)instruction.mOperands[2]);

			case Dwarf.DW_CFA_def_cfa_expression: row.mCFA = .(instruction.mExpression, false);
			}
		}
		return .Ok;
	}
}

/// An entry of .debug_frame or .eh_frame.
abstract class DWARFFrameEntry
{
	public bool mIs64;
	public uint64 mOffset, mLength;
	public DWARFCFIProgram mProgram ~ delete _;

	public abstract void Dump(DWARFContext context, OutStream stream, DIDumpOptions options);

	/// Visits the rows of the table that the instructions stand for.
	public abstract Result<void, StringView> UnwindRows(TextArena text, DWARFCFIProgram.RowVisitor visit);

	protected void DumpRows(DWARFContext context, OutStream stream, DIDumpOptions options, StringView failure)
	{
		// After an error none of the rows is written.
		let rows = scope String();
		let rowStream = scope OutStream(rows);
		let result = UnwindRows(context.mText, scope (row) => row.Dump(rowStream, options, mProgram));
		rowStream.Flush();
		if (result case .Err(let error))
			context.Error(context.Text("{}{}{}", failure, DWARFContext.cSeparator, error));
		else
			stream.Write(rows);
		stream.Write('\n');
	}
}

/// What entries for functions have in common.
class DWARFCIE : DWARFFrameEntry
{
	public uint8 mVersion, mAddressSize, mSegmentSize;
	public StringView mAugmentation;
	public uint64 mReturnAddressRegister;
	public Span<uint8> mAugmentationData;
	public uint8 mFDEPointerEncoding = Dwarf.DW_EH_PE_absptr;
	public uint8 mLSDAPointerEncoding = Dwarf.DW_EH_PE_omit;
	public uint64? mPersonality;
	public uint8? mPersonalityEncoding;

	/// What an entry has instead of an offset if it is one of these.
	public static uint64 Id(bool is64, bool isEH) => isEH ? 0 : (is64 ? uint64.MaxValue : uint32.MaxValue);

	public override Result<void, StringView> UnwindRows(TextArena text, DWARFCFIProgram.RowVisitor visit)
	{
		if (mProgram.mInstructions.IsEmpty)
			return .Ok;
		let row = scope DWARFUnwindRow();
		Try!(mProgram.Run(row, null, text, visit));
		if (!row.IsEmpty)
			visit(row);
		return .Ok;
	}

	public override void Dump(DWARFContext context, OutStream stream, DIDumpOptions options)
	{
		stream.HexDigits(mOffset, 8);
		if (options.mIsEH && (mLength == 0))
		{
			stream.Write(" ZERO terminator\n");
			return;
		}
		stream.Write(' ').HexDigits(mLength, mIs64 ? 16 : 8).Write(' ').HexDigits(Id(mIs64, options.mIsEH), (mIs64 && !options.mIsEH) ? 16 : 8);
		stream.Write(" CIE\n  Format:                ").Write(Dwarf.FormatName(mIs64)).Write('\n');
		if (options.mIsEH && (mVersion != 1))
			stream.Write("WARNING: unsupported CIE version\n");
		stream.Write("  Version:               ").Dec(mVersion).Write("\n  Augmentation:          \"").Write(mAugmentation).Write("\"\n");
		if (mVersion >= 4)
			stream.Write("  Address size:          ").Dec(mAddressSize).Write("\n  Segment desc size:     ").Dec(mSegmentSize).Write('\n');
		stream.Write("  Code alignment factor: ").Dec((uint32)mProgram.mCodeAlign).Write('\n');
		stream.Write("  Data alignment factor: ").SDec((int32)mProgram.mDataAlign).Write('\n');
		stream.Write("  Return address column: ").SDec((int32)mReturnAddressRegister).Write('\n');
		if (mPersonality != null)
			stream.Write("  Personality Address: ").HexDigits(mPersonality.Value, 16).Write('\n');
		if (!mAugmentationData.IsEmpty)
		{
			stream.Write("  Augmentation data:    ");
			for (let byte in mAugmentationData)
				stream.Write(' ').HexDigits(byte, 2, true);
			stream.Write('\n');
		}
		stream.Write('\n');
		mProgram.Dump(stream, options);
		stream.Write('\n');
		DumpRows(context, stream, options, "decoding the CIE opcodes into rows failed");
	}
}

/// How the frames of a function are laid out.
class DWARFFDE : DWARFFrameEntry
{
	public uint64 mCIEPointer, mInitialLocation, mAddressRange;
	public DWARFCIE mCIE;
	public uint64? mLSDAAddress;

	public override Result<void, StringView> UnwindRows(TextArena text, DWARFCFIProgram.RowVisitor visit)
	{
		if (mCIE == null)
			return .Err(text.Format("unable to get CIE for FDE at offset 0x{0:x}", mOffset));
		if (mCIE.mProgram.mInstructions.IsEmpty && mProgram.mInstructions.IsEmpty)
			return .Ok;
		let row = scope DWARFUnwindRow();
		row.mAddress = mInitialLocation;
		row.mHasAddress = true;
		Try!(mCIE.mProgram.Run(row, null, text, visit));
		let initial = scope List<(uint32 register, DWARFUnwindLocation location)>();
		initial.AddRange(row.mRegisters);
		Try!(mProgram.Run(row, initial, text, visit));
		if (!row.IsEmpty)
			visit(row);
		return .Ok;
	}

	public override void Dump(DWARFContext context, OutStream stream, DIDumpOptions options)
	{
		stream.HexDigits(mOffset, 8).Write(' ').HexDigits(mLength, mIs64 ? 16 : 8).Write(' ').HexDigits(mCIEPointer, (mIs64 && !options.mIsEH) ? 16 : 8);
		stream.Write(" FDE cie=");
		if (mCIE != null)
			stream.HexDigits(mCIE.mOffset, 8);
		else
			stream.Write("<invalid offset>");
		stream.Write(" pc=").HexDigits(mInitialLocation, 8).Write("...").HexDigits(mInitialLocation &+ mAddressRange, 8).Write('\n');
		stream.Write("  Format:       ").Write(Dwarf.FormatName(mIs64)).Write('\n');
		if (mLSDAAddress != null)
			stream.Write("  LSDA Address: ").HexDigits(mLSDAAddress.Value, 16).Write('\n');
		mProgram.Dump(stream, options, mInitialLocation);
		stream.Write('\n');
		DumpRows(context, stream, options, "decoding the FDE opcodes into rows failed");
	}
}

/// The section .debug_frame or .eh_frame.
class DWARFDebugFrame
{
	readonly DWARFContext mContext;
	public readonly bool mIsEH;
	/// Where .eh_frame is in memory.
	public readonly uint64 mAddress;
	public List<DWARFFrameEntry> mEntries = new .() ~ DeleteContainerAndItems!(_);

	public this(DWARFContext context, bool isEH, uint64 address)
	{
		mContext = context;
		mIsEH = isEH;
		mAddress = address;
	}

	public Result<void, StringView> Parse(DWARFDataExtractor sectionData)
	{
		var data = sectionData;
		let text = mContext.mText;
		let arch = mContext.mObject.mFile.ArchName;
		uint64 offset = 0;
		let cies = scope Dictionary<uint64, DWARFCIE>();
		while (data.IsValidOffset(offset))
		{
			let start = offset;
			var c = DataExtractor.Cursor(offset);
			let length = data.InitialLength(ref c, let is64);
			offset = c.mOffset;
			if (length == 0)
			{
				let cie = new DWARFCIE();
				cie.mIs64 = is64;
				cie.mOffset = start;
				cie.mProgram = new .(0, 0, arch);
				cie.mFDEPointerEncoding = cie.mLSDAPointerEncoding = 0;
				mEntries.Add(cie);
				break;
			}

			let structureStart = offset;
			let structureEnd = offset &+ length;
			let id = data.Relocated(ref c, (is64 && !mIsEH) ? 8 : 4);
			if (c.HasFailed)
				return .Err(text.Format("{}", c.mError));
			offset = c.mOffset;

			DWARFFrameEntry entry;
			if (id == DWARFCIE.Id(is64, mIsEH))
			{
				let cie = new DWARFCIE();
				entry = cie;
				mEntries.Add(cie);
				Try!(ReadCIE(cie, start, ref data, ref offset, arch));
				cies[start] = cie;
			}
			else
			{
				let fde = new DWARFFDE();
				entry = fde;
				mEntries.Add(fde);
				fde.mCIEPointer = id;
				cies.TryGetValue(mIsEH ? (structureStart &- id) : id, out fde.mCIE);
				fde.mProgram = new .((fde.mCIE != null) ? fde.mCIE.mProgram.mCodeAlign : 0, (fde.mCIE != null) ? fde.mCIE.mProgram.mDataAlign : 0, arch);
				if (mIsEH)
					Try!(ReadEHFields(fde, start, data, ref offset));
				else
				{
					fde.mInitialLocation = data.Relocated(ref offset, data.mAddressSize);
					fde.mAddressRange = data.Relocated(ref offset, data.mAddressSize);
				}
			}
			entry.mIs64 = is64;
			entry.mOffset = start;
			entry.mLength = length;
			Try!(entry.mProgram.Parse(data, ref offset, structureEnd, text));
			if (offset != structureEnd)
				return .Err(text.Format("parsing entry instructions at 0x{0:x} failed", start));
		}
		return .Ok;
	}

	Result<void, StringView> ReadCIE(DWARFCIE cie, uint64 start, ref DWARFDataExtractor data, ref uint64 offset, StringView arch)
	{
		let text = mContext.mText;
		cie.mVersion = data.U8(ref offset);
		cie.mAugmentation = data.CStr(ref offset);
		cie.mAddressSize = (cie.mVersion < 4) ? data.mAddressSize : data.U8(ref offset);
		data.mAddressSize = cie.mAddressSize;
		cie.mSegmentSize = (cie.mVersion < 4) ? 0 : data.U8(ref offset);
		let codeAlign = data.ULEB128(ref offset);
		cie.mProgram = new .(codeAlign, data.SLEB128(ref offset), arch);
		cie.mReturnAddressRegister = (cie.mVersion == 1) ? data.U8(ref offset) : data.ULEB128(ref offset);
		if (!mIsEH)
			return .Ok;

		uint64? dataEnd = null;
		uint64 dataStart = 0;
		for (let letter in cie.mAugmentation.RawChars)
		{
			switch (letter)
			{
			case 'L': cie.mLSDAPointerEncoding = data.U8(ref offset);
			case 'P':
				if (cie.mPersonality != null)
					return .Err(text.Format("duplicate personality in entry at 0x{0:x}", start));
				let encoding = data.U8(ref offset);
				cie.mPersonalityEncoding = encoding;
				if (data.EncodedPointer(ref offset, encoding, (mAddress != 0) ? (mAddress &+ offset) : 0, let value))
					cie.mPersonality = value;
			case 'R': cie.mFDEPointerEncoding = data.U8(ref offset);
			case 'S', 'B', 'G':
			case 'z':
				if (@letter.Index != 0)
					return .Err(text.Format("'z' must be the first character at 0x{0:x}", start));
				let length = data.ULEB128(ref offset);
				dataStart = offset;
				dataEnd = offset &+ length;
			default:
				return .Err(text.Format("unknown augmentation character {0} in entry at 0x{1:x}", letter, start));
			}
		}
		if (dataEnd != null)
		{
			if (offset != dataEnd.Value)
				return .Err(text.Format("parsing augmentation data at 0x{0:x} failed", start));
			cie.mAugmentationData = data.mData.Slice((.)dataStart, (.)(offset - dataStart));
		}
		return .Ok;
	}

	Result<void, StringView> ReadEHFields(DWARFFDE fde, uint64 start, DWARFDataExtractor data, ref uint64 offset)
	{
		let text = mContext.mText;
		let cie = fde.mCIE;
		if (cie == null)
			return .Err(text.Format("parsing FDE data at 0x{0:x} failed due to missing CIE", start));
		if (data.EncodedPointer(ref offset, cie.mFDEPointerEncoding, mAddress &+ offset, let location))
			fde.mInitialLocation = location;
		if (data.EncodedPointer(ref offset, cie.mFDEPointerEncoding, 0, let range))
			fde.mAddressRange = range;
		if (cie.mAugmentation.IsEmpty)
			return .Ok;
		let length = data.ULEB128(ref offset);
		let end = offset &+ length;
		if ((cie.mLSDAPointerEncoding != Dwarf.DW_EH_PE_omit) &&
			data.EncodedPointer(ref offset, cie.mLSDAPointerEncoding, (mAddress != 0) ? (mAddress &+ offset) : 0, let lsda))
			fde.mLSDAAddress = lsda;
		if (offset != end)
			return .Err(text.Format("parsing augmentation data at 0x{0:x} failed", start));
		return .Ok;
	}

	/// All entries, or only the one at an offset.
	public void Dump(OutStream stream, DIDumpOptions options, uint64? offset)
	{
		var options;
		options.mIsEH = mIsEH;
		if (offset == null)
			stream.Write('\n');
		for (let entry in mEntries)
		{
			if ((offset == null) || (entry.mOffset == offset.Value))
				entry.Dump(mContext, stream, options);
		}
	}
}
