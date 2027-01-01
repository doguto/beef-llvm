// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/MC/MCDwarf.cpp
using System;
using System.Collections;
using BeefLLVM.Support;

namespace BeefLLVM.MC;

static class MCDwarf
{
	/// How pointers in unwind tables are stored: a format, plus what they are relative to.
	public const int DW_EH_PE_absptr = 0x00;
	public const int DW_EH_PE_udata2 = 0x02;
	public const int DW_EH_PE_udata4 = 0x03;
	public const int DW_EH_PE_udata8 = 0x04;
	public const int DW_EH_PE_signed = 0x08;
	public const int DW_EH_PE_sdata2 = 0x0A;
	public const int DW_EH_PE_sdata4 = 0x0B;
	public const int DW_EH_PE_sdata8 = 0x0C;
	public const int DW_EH_PE_pcrel = 0x10;
	public const int DW_EH_PE_uleb128 = 0x01;
	/// There is no value.
	public const int DW_EH_PE_omit = 0xFF;
	/// The pointer is the address of the value.
	public const int DW_EH_PE_indirect = 0x80;

	public const uint8 DW_CFA_advance_loc = 0x40;
	public const uint8 DW_CFA_offset = 0x80;
	public const uint8 DW_CFA_restore = 0xC0;
	public const uint8 DW_CFA_advance_loc1 = 0x02;
	public const uint8 DW_CFA_advance_loc2 = 0x03;
	public const uint8 DW_CFA_advance_loc4 = 0x04;
	public const uint8 DW_CFA_offset_extended = 0x05;
	public const uint8 DW_CFA_restore_extended = 0x06;
	public const uint8 DW_CFA_undefined = 0x07;
	public const uint8 DW_CFA_same_value = 0x08;
	public const uint8 DW_CFA_register = 0x09;
	public const uint8 DW_CFA_remember_state = 0x0A;
	public const uint8 DW_CFA_restore_state = 0x0B;
	public const uint8 DW_CFA_def_cfa = 0x0C;
	public const uint8 DW_CFA_def_cfa_register = 0x0D;
	public const uint8 DW_CFA_def_cfa_offset = 0x0E;
	public const uint8 DW_CFA_offset_extended_sf = 0x11;
	public const uint8 DW_CFA_val_offset = 0x14;
	public const uint8 DW_CFA_val_offset_sf = 0x15;
	public const uint8 DW_CFA_GNU_window_save = 0x2D;
	public const uint8 DW_CFA_GNU_args_size = 0x2E;
	public const uint8 DW_CFA_LLVM_def_aspace_cfa = 0x30;
}

/// One rule for finding the registers of the caller.
class MCCFIInstruction
{
	public enum OpType
	{
		case SameValue, RememberState, RestoreState, Offset, DefCfaRegister, DefCfaOffset, DefCfa, RelOffset, AdjustCfaOffset, Escape, Restore,
			Undefined, Register, GnuArgsSize, ValOffset, WindowSave, DefAspaceCfa, Label;
	}

	public OpType mOperation;
	/// Where the rule starts to apply, null for the start of the function.
	public MCSymbol mLabel;
	/// DWARF numbers.
	public int mRegister;
	/// For DefAspaceCfa the address space.
	public int mRegister2;
	public int64 mOffset;
	/// Of Label.
	public MCSymbol mCFILabel;
	/// Of Escape.
	public List<uint8> mBytes ~ delete _;

	public this(OpType operation)
	{
		mOperation = operation;
	}
}

/// The unwind information of a function.
class MCDwarfFrameInfo
{
	public MCSymbol mBegin;
	public MCSymbol mEnd;
	public MCSymbol mPersonality;
	public MCSymbol mLsda;
	public List<MCCFIInstruction> mInstructions = new .() ~ DeleteContainerAndItems!(_);
	public uint32 mPersonalityEncoding;
	public uint32 mLsdaEncoding;
	public bool mIsSignalFrame;
	public bool mIsSimple;
	/// DWARF number of the register the return address is in, uint32.MaxValue for the default one.
	public uint32 mRAReg = uint32.MaxValue;

	/// Frames that are equal can share a CIE.
	public int CompareCIE(MCDwarfFrameInfo other)
	{
		var result = ((mPersonality != null) ? mPersonality.mName : "") <=> ((other.mPersonality != null) ? other.mPersonality.mName : "");
		if (result == 0)
			result = mPersonalityEncoding <=> other.mPersonalityEncoding;
		if (result == 0)
			result = mLsdaEncoding <=> other.mLsdaEncoding;
		if (result == 0)
			result = (mIsSignalFrame ? 1 : 0) <=> (other.mIsSignalFrame ? 1 : 0);
		if (result == 0)
			result = (mIsSimple ? 1 : 0) <=> (other.mIsSimple ? 1 : 0);
		if (result == 0)
			result = mRAReg <=> other.mRAReg;
		return result;
	}
}

/// Writes .eh_frame and .debug_frame.
class MCDwarfFrameEmitter
{
	MCObjectStreamer mStreamer;
	MCContext mContext;
	int64 mCFAOffset;
	int64 mInitialCFAOffset;

	bool mIsEH;

	this(MCObjectStreamer streamer, bool isEH)
	{
		mIsEH = isEH;
		mStreamer = streamer;
		mContext = streamer.mContext;
	}

	/// Appends the shortest instruction that advances the location by delta bytes.
	public static void EncodeAdvanceLoc(uint64 delta, List<uint8> bytes)
	{
		if (delta == 0)
			return;
		int size;
		if (delta < 64)
		{
			bytes.Add(MCDwarf.DW_CFA_advance_loc | (uint8)delta);
			return;
		}
		if (delta < 0x100)
		{
			bytes.Add(MCDwarf.DW_CFA_advance_loc1);
			size = 1;
		}
		else if (delta < 0x10000)
		{
			bytes.Add(MCDwarf.DW_CFA_advance_loc2);
			size = 2;
		}
		else
		{
			if (delta > uint32.MaxValue)
				Runtime.FatalError("function too large for unwind information");
			bytes.Add(MCDwarf.DW_CFA_advance_loc4);
			size = 4;
		}
		for (int i < size)
			bytes.Add((uint8)(delta >> (i * 8)));
	}

	/// Emits .eh_frame or .debug_frame.
	public static void Emit(MCObjectStreamer streamer, Span<MCDwarfFrameInfo> frames, bool isEH)
	{
		let emitter = scope MCDwarfFrameEmitter(streamer, isEH);
		streamer.SwitchSection(isEH ? streamer.mContext.ObjectFileInfo.EHFrameSection : streamer.mContext.ObjectFileInfo.DwarfFrameSection);
		// Frames that can share a CIE follow each other, otherwise in order.
		let sorted = scope List<(MCDwarfFrameInfo frame, int index)>();
		for (int i < frames.Length)
			sorted.Add((frames[i], i));
		sorted.Sort(scope (lhs, rhs) =>
			{
				let result = lhs.frame.CompareCIE(rhs.frame);
				return (result != 0) ? result : (lhs.index <=> rhs.index);
			});

		MCDwarfFrameInfo last = null;
		MCSymbol cieStart = null;
		for (int i < sorted.Count)
		{
			let frame = sorted[i].frame;
			if ((last == null) || (isEH && (last.CompareCIE(frame) != 0)))
				cieStart = emitter.EmitCIE(frame);
			last = frame;
			emitter.EmitFDE(cieStart, frame, i == sorted.Count - 1);
		}
	}

	int GetSizeForEncoding(int encoding)
	{
		switch (encoding & 0x0F)
		{
		case MCDwarf.DW_EH_PE_absptr, MCDwarf.DW_EH_PE_signed: return mContext.mAsmInfo.mCodePointerSize;
		case MCDwarf.DW_EH_PE_udata2, MCDwarf.DW_EH_PE_sdata2: return 2;
		case MCDwarf.DW_EH_PE_udata4, MCDwarf.DW_EH_PE_sdata4: return 4;
		case MCDwarf.DW_EH_PE_udata8, MCDwarf.DW_EH_PE_sdata8: return 8;
		default: Runtime.FatalError(scope $"unknown pointer encoding {encoding}");
		}
	}

	void EmitEncodedSymbol(MCSymbol symbol, int encoding)
	{
		let size = GetSizeForEncoding(encoding);
		if ((encoding & MCDwarf.DW_EH_PE_pcrel) == 0)
		{
			mStreamer.EmitSymbolValue(symbol, size);
			return;
		}
		let pc = mContext.CreateTempSymbol();
		mStreamer.EmitLabel(pc);
		mStreamer.EmitAbsoluteSymbolDiff(symbol, pc, size);
	}

	MCSymbol EmitCIE(MCDwarfFrameInfo frame)
	{
		let asmInfo = mContext.mAsmInfo;
		let start = mContext.CreateTempSymbol();
		mStreamer.EmitLabel(start);
		let end = mContext.CreateTempSymbol();
		let isDwarf64 = EmitDwarf64Mark();
		// The length does not include its own field.
		mStreamer.EmitValue(MCBinaryExpr.CreateSub(MCBinaryExpr.CreateSub(end, start, mContext), MCConstantExpr.Create(isDwarf64 ? 12 : 4, mContext),
			mContext), OffsetSize);
		mStreamer.EmitIntValue(mIsEH ? 0 : (isDwarf64 ? uint64.MaxValue : uint32.MaxValue), OffsetSize);
		let version = (mIsEH || (mContext.mDwarfVersion == 2)) ? 1 : Math.Min(mContext.mDwarfVersion, 4);
		mStreamer.EmitInt8((.)version);

		if (mIsEH)
		{
			let augmentation = scope String("z");
			if (frame.mPersonality != null)
				augmentation.Append('P');
			if (frame.mLsda != null)
				augmentation.Append('L');
			augmentation.Append('R');
			if (frame.mIsSignalFrame)
				augmentation.Append('S');
			mStreamer.EmitBytes(augmentation);
		}
		mStreamer.EmitInt8(0);
		if (version >= 4)
		{
			mStreamer.EmitInt8((.)asmInfo.mCodePointerSize);
			// The size of segment selectors
			mStreamer.EmitInt8(0);
		}

		mStreamer.EmitULEB128IntValue((.)asmInfo.mMinInstAlignment);
		mStreamer.EmitSLEB128IntValue(asmInfo.mStackGrowth);
		let registerInfo = mContext.mRegisterInfo;
		let returnRegister = (frame.mRAReg != uint32.MaxValue) ? (uint32)frame.mRAReg : (uint32)registerInfo.GetDwarfRegNum(registerInfo.RARegister);
		if (version == 1)
			mStreamer.EmitInt8((.)returnRegister);
		else
			mStreamer.EmitULEB128IntValue(returnRegister);
		if (mIsEH)
			EmitAugmentationData(frame);

		if (!frame.mIsSimple)
			EmitInstructions(asmInfo.mInitialFrameState, null);
		mInitialCFAOffset = mCFAOffset;
		mStreamer.EmitValueToAlignment(mIsEH ? 4 : (.)asmInfo.mCodePointerSize);
		mStreamer.EmitLabel(end);
		return start;
	}

	void EmitAugmentationData(MCDwarfFrameInfo frame)
	{
		int augmentationLength = 1;
		if (frame.mPersonality != null)
			augmentationLength += 1 + GetSizeForEncoding(frame.mPersonalityEncoding);
		if (frame.mLsda != null)
			augmentationLength++;
		mStreamer.EmitULEB128IntValue((.)augmentationLength);
		if (frame.mPersonality != null)
		{
			mStreamer.EmitInt8(frame.mPersonalityEncoding);
			EmitEncodedSymbol(frame.mPersonality, frame.mPersonalityEncoding);
		}
		if (frame.mLsda != null)
			mStreamer.EmitInt8(frame.mLsdaEncoding);
		mStreamer.EmitInt8((.)mContext.mFDEEncoding);
	}

	int OffsetSize => (!mIsEH && mContext.mIsDwarf64) ? 8 : 4;

	/// Returns whether offsets have 8 bytes.
	bool EmitDwarf64Mark()
	{
		if (OffsetSize == 4)
			return false;
		mStreamer.EmitInt32(uint32.MaxValue);
		return true;
	}

	void EmitFDE(MCSymbol cieStart, MCDwarfFrameInfo frame, bool isLast)
	{
		let start = mContext.CreateTempSymbol();
		let end = mContext.CreateTempSymbol();
		mCFAOffset = mInitialCFAOffset;
		EmitDwarf64Mark();
		mStreamer.EmitAbsoluteSymbolDiff(end, start, OffsetSize);
		mStreamer.EmitLabel(start);
		if (mIsEH)
			mStreamer.EmitAbsoluteSymbolDiff(start, cieStart, OffsetSize);
		else if (mContext.IsCOFF)
			mStreamer.EmitCOFFSecRel32(cieStart, 0);
		else
			mStreamer.EmitSymbolValue(cieStart, OffsetSize);
		let encoding = mIsEH ? mContext.mFDEEncoding : MCDwarf.DW_EH_PE_absptr;
		let addressSize = GetSizeForEncoding(encoding);
		EmitEncodedSymbol(frame.mBegin, encoding);
		mStreamer.EmitAbsoluteSymbolDiff(frame.mEnd, frame.mBegin, addressSize);
		if (mIsEH)
		{
			mStreamer.EmitULEB128IntValue((frame.mLsda != null) ? (.)GetSizeForEncoding(frame.mLsdaEncoding) : 0);
			if (frame.mLsda != null)
				EmitEncodedSymbol(frame.mLsda, frame.mLsdaEncoding);
		}
		EmitInstructions(frame.mInstructions, frame.mBegin);
		mStreamer.EmitValueToAlignment(isLast ? (.)mContext.mAsmInfo.mCodePointerSize : (.)addressSize);
		mStreamer.EmitLabel(end);
	}

	void EmitInstructions(Span<MCCFIInstruction> instructions, MCSymbol start)
	{
		var location = start;
		for (let instruction in instructions)
		{
			let label = instruction.mLabel;
			if ((location != null) && (label != null) && (label != location))
			{
				mStreamer.EmitDwarfAdvanceFrameAddr(location, label);
				location = label;
			}
			EmitInstruction(instruction);
		}
	}

	void EmitInstruction(MCCFIInstruction instruction)
	{
		let register = instruction.mRegister;
		mixin EmitWithRegister(uint8 opcode)
		{
			mStreamer.EmitInt8(opcode);
			mStreamer.EmitULEB128IntValue((.)register);
		}

		switch (instruction.mOperation)
		{
		case .Register:
			EmitWithRegister!(MCDwarf.DW_CFA_register);
			mStreamer.EmitULEB128IntValue((.)instruction.mRegister2);
		case .Undefined:
			EmitWithRegister!(MCDwarf.DW_CFA_undefined);
		case .AdjustCfaOffset, .DefCfaOffset:
			mStreamer.EmitInt8(MCDwarf.DW_CFA_def_cfa_offset);
			mCFAOffset = instruction.mOffset + ((instruction.mOperation == .AdjustCfaOffset) ? mCFAOffset : 0);
			mStreamer.EmitULEB128IntValue((.)mCFAOffset);
		case .DefCfa:
			EmitWithRegister!(MCDwarf.DW_CFA_def_cfa);
			mCFAOffset = instruction.mOffset;
			mStreamer.EmitULEB128IntValue((.)mCFAOffset);
		case .DefAspaceCfa:
			EmitWithRegister!(MCDwarf.DW_CFA_LLVM_def_aspace_cfa);
			mCFAOffset = instruction.mOffset;
			mStreamer.EmitULEB128IntValue((.)mCFAOffset);
			mStreamer.EmitULEB128IntValue((.)instruction.mRegister2);
		case .WindowSave:
			mStreamer.EmitInt8(MCDwarf.DW_CFA_GNU_window_save);
		case .Label:
			mStreamer.EmitLabel(instruction.mCFILabel);
		case .DefCfaRegister:
			EmitWithRegister!(MCDwarf.DW_CFA_def_cfa_register);
		case .Offset, .RelOffset:
			let offset = (instruction.mOffset - ((instruction.mOperation == .RelOffset) ? mCFAOffset : 0)) / mContext.mAsmInfo.mStackGrowth;
			if (offset < 0)
			{
				EmitWithRegister!(MCDwarf.DW_CFA_offset_extended_sf);
				mStreamer.EmitSLEB128IntValue(offset);
			}
			else if (register < 64)
			{
				mStreamer.EmitInt8(MCDwarf.DW_CFA_offset + (uint8)register);
				mStreamer.EmitULEB128IntValue((.)offset);
			}
			else
			{
				EmitWithRegister!(MCDwarf.DW_CFA_offset_extended);
				mStreamer.EmitULEB128IntValue((.)offset);
			}
		case .RememberState:
			mStreamer.EmitInt8(MCDwarf.DW_CFA_remember_state);
		case .RestoreState:
			mStreamer.EmitInt8(MCDwarf.DW_CFA_restore_state);
		case .SameValue:
			EmitWithRegister!(MCDwarf.DW_CFA_same_value);
		case .Restore:
			if (register < 64)
				mStreamer.EmitInt8(MCDwarf.DW_CFA_restore | (uint8)register);
			else
				EmitWithRegister!(MCDwarf.DW_CFA_restore_extended);
		case .GnuArgsSize:
			mStreamer.EmitInt8(MCDwarf.DW_CFA_GNU_args_size);
			mStreamer.EmitULEB128IntValue((.)instruction.mOffset);
		case .Escape:
			mStreamer.EmitBytes((Span<uint8>)instruction.mBytes);
		case .ValOffset:
			let offset = instruction.mOffset / mContext.mAsmInfo.mStackGrowth;
			if (offset < 0)
			{
				EmitWithRegister!(MCDwarf.DW_CFA_val_offset_sf);
				mStreamer.EmitSLEB128IntValue(offset);
			}
			else
			{
				EmitWithRegister!(MCDwarf.DW_CFA_val_offset);
				mStreamer.EmitULEB128IntValue((.)offset);
			}
		}
	}
}
