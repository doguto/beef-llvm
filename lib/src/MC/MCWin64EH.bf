// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/MC/MCWin64EH.cpp: what x86-64 needs
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;

namespace BeefLLVM.MC;

/// Writes the tables that tell Windows how to unwind a function: .pdata and .xdata
static class MCWin64EH
{
	const uint8 cExceptionHandler = 1;
	const uint8 cTerminateHandler = 2;
	const uint8 cChainInfo = 4;

	/// Where an end of a function starts, as an unwind code. Only the final layout tells.
	class EpilogExpr : MCTargetExpr
	{
		readonly WinFrameInfo mFrame;
		readonly WinEpilog mEpilog;
		readonly uint8 mSize;

		public this(WinFrameInfo frame, WinEpilog epilog, uint8 size)
		{
			mFrame = frame;
			mEpilog = epilog;
			mSize = size;
		}

		public override void PrintTarget(String strBuffer, MCAsmInfo asmInfo) =>
			asmInfo.PrintName(strBuffer..Append(":epilog:"), mEpilog.mUnwindV2Start.mName);
		public override MCFragment FindTargetFragment() => mEpilog.mUnwindV2Start.Fragment;

		public override bool EvaluateTarget(out MCValue result, MCAssembler assembler)
		{
			const int64 cMaxOffset = 0x0fff;
			result = default;
			let name = mFrame.mFunction.mName;
			bool Fail(StringView text)
			{
				assembler.mContext.ReportError(scope $"{text} in {name}", mEpilog.mLocation);
				return false;
			}
			if (!GetDistance(assembler, mFrame.mFuncletOrFuncEnd, mEpilog.mUnwindV2Start, let offset))
				return Fail("Failed to evaluate epilog offset for Unwind v2");
			if (offset > cMaxOffset)
				return Fail("Epilog offset is too large for Unwind v2");
			if (!GetDistance(assembler, mEpilog.mEnd, mEpilog.mUnwindV2Start, let size) || (size != mSize - 1))
				return Fail("Size of this epilog does not match size of last epilog");
			result = .(((offset >> 8) << 12) | ((int64)WinUnwindOp.Epilog.Underlying << 8) | (offset & 0xff));
			return true;
		}
	}

	static uint8 CountCodes(List<WinUnwindInstruction> instructions)
	{
		uint8 count = 0;
		for (let inst in instructions)
		{
			switch (inst.mOperation)
			{
			case .PushNonVol, .AllocSmall, .SetFPReg, .PushMachFrame: count &+= 1;
			case .SaveNonVol, .SaveXMM128: count &+= 2;
			case .SaveNonVolBig, .SaveXMM128Big: count &+= 3;
			case .AllocLarge: count &+= (inst.mOffset > 512 * 1024 - 8) ? 3 : 2;
			case .Epilog, .SpareCode: Runtime.FatalError("unsupported unwind code");
			}
		}
		return count;
	}

	static MCExpr Difference(MCStreamer streamer, MCSymbol lhs, MCSymbol rhs) => MCBinaryExpr.CreateSub(lhs, rhs, streamer.mContext);

	static bool GetDistance(MCAssembler assembler, MCSymbol lhs, MCSymbol rhs, out int64 distance) =>
		MCBinaryExpr.CreateSub(lhs, rhs, assembler.mContext).EvaluateAsAbsolute(out distance, assembler);

	static void EmitCode(MCStreamer streamer, MCSymbol begin, WinUnwindInstruction inst)
	{
		var code = inst.mOperation.Underlying;
		streamer.EmitValue(Difference(streamer, inst.mLabel, begin), 1);
		switch (inst.mOperation)
		{
		case .PushNonVol:
			streamer.EmitInt8((.)(code | ((inst.mRegister & 0x0f) << 4)));
		case .AllocLarge:
			if (inst.mOffset > 512 * 1024 - 8)
			{
				streamer.EmitInt8(code | 0x10);
				streamer.EmitIntValue(inst.mOffset & 0xfff8, 2);
				streamer.EmitIntValue(inst.mOffset >> 16, 2);
			}
			else
			{
				streamer.EmitInt8(code);
				streamer.EmitIntValue((inst.mOffset >> 3) & 0xffff, 2);
			}
		case .AllocSmall:
			streamer.EmitInt8((.)(code | ((((inst.mOffset - 8) >> 3) & 0x0f) << 4)));
		case .SetFPReg:
			streamer.EmitInt8(code);
		case .SaveNonVol, .SaveXMM128:
			streamer.EmitInt8((.)(code | ((inst.mRegister & 0x0f) << 4)));
			streamer.EmitIntValue(((inst.mOffset >> 3) & 0xffff) >> ((inst.mOperation == .SaveXMM128) ? 1 : 0), 2);
		case .SaveNonVolBig, .SaveXMM128Big:
			streamer.EmitInt8((.)(code | ((inst.mRegister & 0x0f) << 4)));
			streamer.EmitIntValue(inst.mOffset & ((inst.mOperation == .SaveXMM128Big) ? 0xfff0 : 0xfff8), 2);
			streamer.EmitIntValue(inst.mOffset >> 16, 2);
		case .PushMachFrame:
			streamer.EmitInt8(code | ((inst.mOffset == 1) ? 0x10 : 0));
		case .Epilog, .SpareCode:
			Runtime.FatalError("unsupported unwind code");
		}
	}

	/// An entry of .pdata
	static void EmitRuntimeFunction(MCStreamer streamer, WinFrameInfo frame, uint16 imageRelative)
	{
		let context = streamer.mContext;
		let begin = MCSymbolRefExpr.Create(frame.mBegin, context, imageRelative);
		streamer.EmitValueToAlignment(4);
		streamer.EmitValue(MCBinaryExpr.CreateAdd(begin, MCConstantExpr.Create(0, context), context), 4);
		streamer.EmitValue(MCBinaryExpr.CreateAdd(begin, Difference(streamer, frame.mEnd, frame.mBegin), context), 4);
		streamer.EmitValue(MCSymbolRefExpr.Create(frame.mSymbol, context, imageRelative), 4);
	}

	/// Emits the unwind information of a function into its .xdata section, unless it is there already.
	public static void EmitUnwindInfo(MCWinCOFFStreamer streamer, WinFrameInfo frame, uint16 imageRelative)
	{
		streamer.SwitchSection(streamer.GetAssociatedXDataSection(frame.mTextSection));
		if (frame.mSymbol != null)
			return;
		let context = streamer.mContext;
		let label = context.CreateTempSymbol();
		streamer.EmitValueToAlignment(4);
		streamer.EmitLabel(label);
		frame.mSymbol = label;

		var count = CountCodes(frame.mInstructions);
		var isLastAtEnd = false;
		var needsPadding = false;
		uint8 epilogSize = 0;
		let usesV2 = (frame.mVersion >= 2) && !frame.mEpilogs.IsEmpty;
		if (usesV2)
		{
			let last = frame.mEpilogs.Back;
			let name = frame.mFunction.mName;
			if (!GetDistance(streamer.mAssembler, last.mEnd, last.mUnwindV2Start, let size))
			{
				context.ReportError(scope $"Failed to evaluate epilog size for Unwind v2 in {name}", last.mLocation);
				return;
			}
			if (size >= uint8.MaxValue)
			{
				context.ReportError(scope $"Epilog size is too large for Unwind v2 in {name}", last.mLocation);
				return;
			}
			// The instruction that leaves the function counts, too. The unwinder only compares addresses, so its first byte is enough.
			epilogSize = (.)size + 1;
			// There is a shorter form for one at the end of the function, if that instruction has just one byte.
			isLastAtEnd = GetDistance(streamer.mAssembler, frame.mFuncletOrFuncEnd, last.mUnwindV2Start, let toEnd) && (toEnd == epilogSize);
			var epilogCount = frame.mEpilogs.Count + (isLastAtEnd ? 0 : 1);
			if (epilogCount % 2 != 0)
			{
				needsPadding = true;
				epilogCount++;
			}
			if (count + epilogCount > uint8.MaxValue)
			{
				context.ReportError(scope $"Too many unwind codes with Unwind v2 enabled in {name}", frame.mLocation);
				return;
			}
			count += (.)epilogCount;
		}

		uint8 flags = 0;
		if (frame.mChainedParent != null)
			flags = cChainInfo;
		else
		{
			if (frame.mHandlesUnwind)
				flags |= cTerminateHandler;
			if (frame.mHandlesExceptions)
				flags |= cExceptionHandler;
		}
		streamer.EmitInt8(frame.mVersion | (flags << 3));
		if (frame.mPrologEnd != null)
			streamer.EmitValue(Difference(streamer, frame.mPrologEnd, frame.mBegin), 1);
		else
			streamer.EmitInt8(0);
		streamer.EmitInt8(count);
		uint8 frameRegister = 0;
		if (frame.mLastFrameInst >= 0)
		{
			let inst = frame.mInstructions[frame.mLastFrameInst];
			frameRegister = (.)((inst.mRegister & 0x0f) | (inst.mOffset & 0xf0));
		}
		streamer.EmitInt8(frameRegister);

		if (usesV2)
		{
			for (int i = frame.mEpilogs.Count - 1; i >= 0; i--)
			{
				if (i == frame.mEpilogs.Count - 1)
				{
					streamer.EmitInt8(epilogSize);
					streamer.EmitInt8(WinUnwindOp.Epilog.Underlying | (isLastAtEnd ? 0x10 : 0));
					if (isLastAtEnd)
						continue;
				}
				streamer.EmitFixup(new:(context.mAlloc) EpilogExpr(frame, frame.mEpilogs[i], epilogSize), FixupKind.FK_Data_2, 2);
			}
		}
		if (needsPadding)
			streamer.EmitIntValue((uint64)WinUnwindOp.Epilog.Underlying << 8, 2);

		// The last instruction is the first one to undo.
		for (int i = frame.mInstructions.Count - 1; i >= 0; i--)
			EmitCode(streamer, frame.mBegin, frame.mInstructions[i]);
		// The array always has room for an even number of codes.
		if ((count & 1) != 0)
			streamer.EmitIntValue(0, 2);

		if (flags == cChainInfo)
			EmitRuntimeFunction(streamer, frame.mChainedParent, imageRelative);
		else if (flags != 0)
			streamer.EmitValue(MCSymbolRefExpr.Create(frame.mExceptionHandler, context, imageRelative), 4);
		else if (count == 0)
			// The information has at least 8 bytes.
			streamer.EmitIntValue(0, 4);
	}

	public static void Emit(MCWinCOFFStreamer streamer, List<WinFrameInfo> frames, uint16 imageRelative)
	{
		for (let frame in frames)
			EmitUnwindInfo(streamer, frame, imageRelative);
		for (let frame in frames)
		{
			streamer.SwitchSection(streamer.GetAssociatedPDataSection(frame.mTextSection));
			EmitRuntimeFunction(streamer, frame, imageRelative);
		}
	}
}
