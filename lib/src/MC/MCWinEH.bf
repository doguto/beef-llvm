// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/MC/MCWinEH.h and the Windows unwind information of llvm/lib/MC/MCStreamer.cpp
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;

namespace BeefLLVM.MC;

/// What the unwinder of Windows has to undo after an instruction of a prologue.
enum WinUnwindOp : uint8
{
	PushNonVol, AllocLarge, AllocSmall, SetFPReg, SaveNonVol, SaveNonVolBig, Epilog, SpareCode, SaveXMM128, SaveXMM128Big, PushMachFrame
}

struct WinUnwindInstruction
{
	public MCSymbol mLabel;
	public uint32 mOffset;
	/// The number in the unwind information.
	public uint32 mRegister;
	public WinUnwindOp mOperation;

	public this(WinUnwindOp operation, MCSymbol label, uint32 register, uint32 offset)
	{
		mOperation = operation;
		mLabel = label;
		mRegister = register;
		mOffset = offset;
	}
}

/// An end of a function in the second version of the unwind information.
class WinEpilog
{
	public MCSymbol mStart, mEnd, mUnwindV2Start;
	public char8* mLocation;
}

/// The unwind information of a function or a part of it.
class WinFrameInfo
{
	public const uint8 cDefaultVersion = 1;

	public MCSymbol mBegin, mEnd;
	public MCSymbol mFuncletOrFuncEnd;
	public MCSymbol mExceptionHandler;
	public readonly MCSymbol mFunction;
	public MCSymbol mPrologEnd;
	/// Where the information itself is.
	public MCSymbol mSymbol;
	public MCSection mTextSection;
	/// Where the source starts it
	public char8* mLocation;
	public bool mHandlesUnwind, mHandlesExceptions;
	public bool mEmitAttempted;
	public uint8 mVersion = cDefaultVersion;
	/// The instruction that sets the frame register, or -1.
	public int mLastFrameInst = -1;
	public readonly WinFrameInfo mChainedParent;
	public List<WinUnwindInstruction> mInstructions = new .() ~ delete _;
	public List<WinEpilog> mEpilogs = new .() ~ DeleteContainerAndItems!(_);

	public this(MCSymbol func, MCSymbol begin, WinFrameInfo chainedParent = null)
	{
		mFunction = func;
		mBegin = begin;
		mChainedParent = chainedParent;
	}
}

extension MCStreamer
{
	protected List<WinFrameInfo> mWinFrames = new .() ~ DeleteContainerAndItems!(_);
	protected WinFrameInfo mCurrentWinFrame;
	WinEpilog mCurrentWinEpilog;
	public bool HasUnfinishedWinFrame => (mCurrentWinFrame != null) && (mCurrentWinFrame.mEnd == null);
	/// Where the parts of the current function start in mWinFrames.
	int mWinProcStart;
	uint32 mNextWinCFIID;

	/// A label here. Text does not need one, so that gets one without a name.
	MCSymbol EmitWinLabel() => EmitCFILabel() ?? mContext.UnnamedSymbol;

	protected virtual void EmitWindowsUnwindTables(WinFrameInfo frame)
	{
	}

	WinFrameInfo GetValidWinFrame(char8* location)
	{
		if (!mContext.mAsmInfo.UsesWindowsCFI)
		{
			mContext.ReportError(".seh_* directives are not supported on this target", location);
			return null;
		}
		if ((mCurrentWinFrame == null) || (mCurrentWinFrame.mEnd != null))
		{
			mContext.ReportError(".seh_ directive must appear within an active frame", location);
			return null;
		}
		return mCurrentWinFrame;
	}

	public virtual void EmitWinCFIStartProc(MCSymbol symbol, char8* location = null)
	{
		if (!mContext.mAsmInfo.UsesWindowsCFI)
		{
			mContext.ReportError(".seh_* directives are not supported on this target", location);
			return;
		}
		if ((mCurrentWinFrame != null) && (mCurrentWinFrame.mEnd == null))
			mContext.ReportError("Starting a function before ending the previous one!", location);
		let start = EmitWinLabel();
		mWinProcStart = mWinFrames.Count;
		mCurrentWinFrame = new .(symbol, start) { mTextSection = mCurrentSection, mLocation = location };
		mWinFrames.Add(mCurrentWinFrame);
	}

	public virtual void EmitWinCFIEndProc(char8* location = null)
	{
		let frame = GetValidWinFrame(location);
		if (frame == null)
			return;
		if (frame.mChainedParent != null)
			mContext.ReportError("Not all chained regions terminated!", location);
		frame.mEnd = EmitWinLabel();
		if (frame.mFuncletOrFuncEnd == null)
			frame.mFuncletOrFuncEnd = frame.mEnd;
		for (int i = mWinProcStart; i < mWinFrames.Count; i++)
			EmitWindowsUnwindTables(mWinFrames[i]);
		SwitchSection(frame.mTextSection);
	}

	public virtual void EmitWinCFIFuncletOrFuncEnd(char8* location = null)
	{
		let frame = GetValidWinFrame(location);
		if (frame == null)
			return;
		if (frame.mChainedParent != null)
			mContext.ReportError("Not all chained regions terminated!", location);
		frame.mFuncletOrFuncEnd = EmitWinLabel();
	}

	public virtual void EmitWinCFIStartChained(char8* location = null)
	{
		let frame = GetValidWinFrame(location);
		if (frame == null)
			return;
		mCurrentWinFrame = new .(frame.mFunction, EmitWinLabel(), frame) { mTextSection = mCurrentSection };
		mWinFrames.Add(mCurrentWinFrame);
	}

	public virtual void EmitWinCFIEndChained(char8* location = null)
	{
		let frame = GetValidWinFrame(location);
		if (frame == null)
			return;
		if (frame.mChainedParent == null)
		{
			mContext.ReportError("End of a chained region outside a chained region!", location);
			return;
		}
		frame.mEnd = EmitWinLabel();
		mCurrentWinFrame = frame.mChainedParent;
	}

	public virtual void EmitWinEHHandler(MCSymbol symbol, bool unwind, bool except, char8* location = null)
	{
		let frame = GetValidWinFrame(location);
		if (frame == null)
			return;
		if (frame.mChainedParent != null)
		{
			mContext.ReportError("Chained unwind areas can't have handlers!", location);
			return;
		}
		frame.mExceptionHandler = symbol;
		if (!except && !unwind)
			mContext.ReportError("Don't know what kind of handler this is!", location);
		frame.mHandlesUnwind |= unwind;
		frame.mHandlesExceptions |= except;
	}

	public virtual void EmitWinEHHandlerData(char8* location = null)
	{
		let frame = GetValidWinFrame(location);
		if ((frame != null) && (frame.mChainedParent != null))
			mContext.ReportError("Chained unwind areas can't have handlers!", location);
	}

	// Sections

	MCSection GetWinCFISection(MCSection main, MCSection text)
	{
		// If this is the main .text section, use the main unwind info section.
		if (text == mContext.ObjectFileInfo.TextSection)
			return main;
		if (text.mWinCFISectionID == uint32.MaxValue)
			text.mWinCFISectionID = mNextWinCFIID++;
		// If this section is COMDAT, this unwind section should be COMDAT associative with its group.
		MCSymbol key = null;
		if ((text.mFlags & COFF.IMAGE_SCN_LNK_COMDAT) != 0)
		{
			key = text.mGroup;
			// In a GNU environment, we can't use associative comdats. Instead, do what GCC does, which is to make plain comdat selectany section named
			// like ".[px]data$_Z3foov".
			if (!mContext.mAsmInfo.mHasCOFFAssociativeComdats)
			{
				let dollar = text.mName.IndexOf('$');
				let suffix = (dollar >= 0) ? text.mName.Substring(dollar + 1) : "";
				return mContext.GetCOFFSection(scope $"{main.mName}${suffix}", main.mFlags | COFF.IMAGE_SCN_LNK_COMDAT, "", COFF.IMAGE_COMDAT_SELECT_ANY);
			}
		}
		return mContext.GetAssociativeCOFFSection(main, key, text.mWinCFISectionID);
	}

	public MCSection GetAssociatedPDataSection(MCSection text) => GetWinCFISection(mContext.ObjectFileInfo.PDataSection, text);
	public MCSection GetAssociatedXDataSection(MCSection text) => GetWinCFISection(mContext.ObjectFileInfo.XDataSection, text);

	// The instructions of prologues

	uint32 GetSEHRegNum(MCRegister register) => mContext.mRegisterInfo.GetEncodingValue(register);

	void AddWinInstruction(WinFrameInfo frame, WinUnwindOp operation, uint32 register, uint32 offset) =>
		frame.mInstructions.Add(.(operation, EmitWinLabel(), register, offset));

	public virtual void EmitWinCFIPushReg(MCRegister register, char8* location = null)
	{
		if (let frame = GetValidWinFrame(location))
			AddWinInstruction(frame, .PushNonVol, GetSEHRegNum(register), uint32.MaxValue);
	}

	public virtual void EmitWinCFISetFrame(MCRegister register, uint32 offset, char8* location = null)
	{
		let frame = GetValidWinFrame(location);
		if (frame == null)
			return;
		if (frame.mLastFrameInst >= 0)
			mContext.ReportError("frame register and offset can be set at most once", location);
		else if ((offset & 0x0F) != 0)
			mContext.ReportError("offset is not a multiple of 16", location);
		else if (offset > 240)
			mContext.ReportError("frame offset must be less than or equal to 240", location);
		else
		{
			frame.mLastFrameInst = frame.mInstructions.Count;
			AddWinInstruction(frame, .SetFPReg, GetSEHRegNum(register), offset);
		}
	}

	public virtual void EmitWinCFIAllocStack(uint32 size, char8* location = null)
	{
		let frame = GetValidWinFrame(location);
		if (frame == null)
			return;
		if (size == 0)
			mContext.ReportError("stack allocation size must be non-zero", location);
		else if ((size & 7) != 0)
			mContext.ReportError("stack allocation size is not a multiple of 8", location);
		else
			AddWinInstruction(frame, (size > 128) ? .AllocLarge : .AllocSmall, uint32.MaxValue, size);
	}

	public virtual void EmitWinCFISaveReg(MCRegister register, uint32 offset, char8* location = null)
	{
		let frame = GetValidWinFrame(location);
		if (frame == null)
			return;
		if ((offset & 7) != 0)
			mContext.ReportError("register save offset is not 8 byte aligned", location);
		else
			AddWinInstruction(frame, (offset > 512 * 1024 - 8) ? .SaveNonVolBig : .SaveNonVol, GetSEHRegNum(register), offset);
	}

	public virtual void EmitWinCFISaveXMM(MCRegister register, uint32 offset, char8* location = null)
	{
		let frame = GetValidWinFrame(location);
		if (frame == null)
			return;
		if ((offset & 0x0F) != 0)
			mContext.ReportError("offset is not a multiple of 16", location);
		else
			AddWinInstruction(frame, (offset > 512 * 1024 - 8) ? .SaveXMM128Big : .SaveXMM128, GetSEHRegNum(register), offset);
	}

	public virtual void EmitWinCFIPushFrame(bool hasCode, char8* location = null)
	{
		let frame = GetValidWinFrame(location);
		if (frame == null)
			return;
		if (!frame.mInstructions.IsEmpty)
			mContext.ReportError("If present, PushMachFrame must be the first UOP", location);
		else
			AddWinInstruction(frame, .PushMachFrame, uint32.MaxValue, hasCode ? 1 : 0);
	}

	public virtual void EmitWinCFIEndProlog(char8* location = null)
	{
		if (let frame = GetValidWinFrame(location))
			frame.mPrologEnd = EmitWinLabel();
	}

	public virtual void EmitWinCFIBeginEpilogue(char8* location = null)
	{
		let frame = GetValidWinFrame(location);
		if (frame == null)
			return;
		if (frame.mPrologEnd == null)
		{
			mContext.ReportError(scope $"starting epilogue (.seh_startepilogue) before prologue has ended (.seh_endprologue) in {frame.mFunction.mName}", location);
			return;
		}
		mCurrentWinEpilog = new .() { mStart = EmitWinLabel(), mLocation = location };
		frame.mEpilogs.Add(mCurrentWinEpilog);
	}

	public virtual void EmitWinCFIEndEpilogue(char8* location = null)
	{
		let frame = GetValidWinFrame(location);
		if (frame == null)
			return;
		if (mCurrentWinEpilog == null)
			mContext.ReportError(scope $"Stray .seh_endepilogue in {frame.mFunction.mName}", location);
		else if ((frame.mVersion >= 2) && (mCurrentWinEpilog.mUnwindV2Start == null))
			mContext.ReportError(scope $"Missing .seh_unwindv2start in {frame.mFunction.mName}", location);
		else
		{
			mCurrentWinEpilog.mEnd = EmitWinLabel();
			mCurrentWinEpilog = null;
		}
	}

	public virtual void EmitWinCFIUnwindV2Start(char8* location = null)
	{
		let frame = GetValidWinFrame(location);
		if (frame == null)
			return;
		if (mCurrentWinEpilog == null)
			mContext.ReportError(scope $"Stray .seh_unwindv2start in {frame.mFunction.mName}", location);
		else if (mCurrentWinEpilog.mUnwindV2Start != null)
			mContext.ReportError(scope $"Duplicate .seh_unwindv2start in {frame.mFunction.mName}", location);
		else
			mCurrentWinEpilog.mUnwindV2Start = EmitWinLabel();
	}

	public virtual void EmitWinCFIUnwindVersion(uint8 version, char8* location = null)
	{
		let frame = GetValidWinFrame(location);
		if (frame == null)
			return;
		if (frame.mVersion != WinFrameInfo.cDefaultVersion)
			mContext.ReportError(scope $"Duplicate .seh_unwindversion in {frame.mFunction.mName}", location);
		else if (version != 2)
			mContext.ReportError(scope $"Unsupported version specified in .seh_unwindversion in {frame.mFunction.mName}", location);
		else
			frame.mVersion = version;
	}

	// What else only COFF files have. An object without these ignores them.

	public virtual void BeginCOFFSymbolDef(MCSymbol symbol) => Runtime.FatalError("this output has no COFF symbols");
	public virtual void EmitCOFFSymbolStorageClass(uint32 storageClass) => Runtime.FatalError("this output has no COFF symbols");
	public virtual void EmitCOFFSymbolType(uint32 type) => Runtime.FatalError("this output has no COFF symbols");
	public virtual void EndCOFFSymbolDef() => Runtime.FatalError("this output has no COFF symbols");
	public virtual void EmitCOFFSafeSEH(MCSymbol symbol) {}
	public virtual void EmitCOFFSymbolIndex(MCSymbol symbol) {}
	public virtual void EmitCOFFSectionIndex(MCSymbol symbol) {}
	public virtual void EmitCOFFSecRel32(MCSymbol symbol, uint64 offset) {}
	public virtual void EmitCOFFImgRel32(MCSymbol symbol, int64 offset) {}
	public virtual void EmitCOFFSecNumber(MCSymbol symbol) {}
	public virtual void EmitCOFFSecOffset(MCSymbol symbol) {}

	/// Describes a function or a variable of a COFF file.
	public void EmitCOFFSymbolDef(MCSymbol symbol, uint32 storageClass, uint32 type)
	{
		BeginCOFFSymbolDef(symbol);
		EmitCOFFSymbolStorageClass(storageClass);
		EmitCOFFSymbolType(type);
		EndCOFFSymbolDef();
	}
	public void EmitCOFFFunctionDef(MCSymbol symbol, bool isLocal) => EmitCOFFSymbolDef(symbol,
		isLocal ? COFF.IMAGE_SYM_CLASS_STATIC : COFF.IMAGE_SYM_CLASS_EXTERNAL, COFF.IMAGE_SYM_DTYPE_FUNCTION << COFF.SCT_COMPLEX_TYPE_SHIFT);
}
