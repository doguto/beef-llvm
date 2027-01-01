// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/MCTargetDesc/X86WinCOFFTargetStreamer.cpp
using System;
using System.Collections;
using BeefLLVM.MC;

namespace BeefLLVM.Target;

/// Takes the .cv_fpo_ directives, which tell debuggers of 32-bit Windows how to unwind a function. Without a subclass they have no effect.
class X86TargetStreamer : MCTargetStreamer
{
	public static Self Of(MCStreamer streamer) => (.)streamer.mTargetStreamer;

	public this(MCStreamer streamer) : base(streamer)
	{
	}

	public virtual void EmitFPOProc(MCSymbol symbol, uint32 paramsSize, char8* location = null) {}
	public virtual void EmitFPOEndPrologue(char8* location = null) {}
	public virtual void EmitFPOEndProc(char8* location = null) {}
	public virtual void EmitFPOData(MCSymbol symbol, char8* location = null) {}
	public virtual void EmitFPOPushReg(MCRegister register, char8* location = null) {}
	public virtual void EmitFPOStackAlloc(uint32 size, char8* location = null) {}
	public virtual void EmitFPOStackAlign(uint32 alignment, char8* location = null) {}
	public virtual void EmitFPOSetFrame(MCRegister register, char8* location = null) {}
}

class X86WinCOFFAsmTargetStreamer : X86TargetStreamer
{
	readonly String mOutput;
	readonly MCInstPrinter mPrinter;

	public this(MCStreamer streamer, String output, MCInstPrinter printer) : base(streamer)
	{
		mOutput = output;
		mPrinter = printer;
	}

	void Print(StringView directive, MCSymbol symbol, StringView rest = "")
	{
		mOutput.Append('\t');
		mOutput.Append(directive);
		mOutput.Append('\t');
		mStreamer.mContext.mAsmInfo.PrintName(mOutput, symbol.mName);
		mOutput.Append(rest);
		mOutput.Append('\n');
	}

	void Print(StringView directive, MCRegister register)
	{
		mOutput.Append('\t');
		mOutput.Append(directive);
		mOutput.Append('\t');
		mPrinter.PrintRegName(mOutput, register);
		mOutput.Append('\n');
	}

	public override void EmitFPOProc(MCSymbol symbol, uint32 paramsSize, char8* location = null) => Print(".cv_fpo_proc", symbol, scope $" {paramsSize}");
	public override void EmitFPOEndPrologue(char8* location = null) => mOutput.Append("\t.cv_fpo_endprologue\n");
	public override void EmitFPOEndProc(char8* location = null) => mOutput.Append("\t.cv_fpo_endproc\n");
	public override void EmitFPOData(MCSymbol symbol, char8* location = null) => Print(".cv_fpo_data", symbol);
	public override void EmitFPOPushReg(MCRegister register, char8* location = null) => Print(".cv_fpo_pushreg", register);
	public override void EmitFPOStackAlloc(uint32 size, char8* location = null) => mOutput.AppendF("\t.cv_fpo_stackalloc\t{}\n", size);
	public override void EmitFPOStackAlign(uint32 alignment, char8* location = null) => mOutput.AppendF("\t.cv_fpo_stackalign\t{}\n", alignment);
	public override void EmitFPOSetFrame(MCRegister register, char8* location = null) => Print(".cv_fpo_setframe", register);
}

/// Collects the directives of each function for the table that .cv_fpo_data emits.
class X86WinCOFFTargetStreamer : X86TargetStreamer
{
	enum Operation
	{
		case PushReg(MCRegister register);
		case StackAlloc(uint32 size);
		case StackAlign(uint32 alignment);
		case SetFrame(MCRegister register);
	}

	class Function
	{
		public MCSymbol mSymbol, mBegin, mPrologueEnd, mEnd;
		public uint32 mParamsSize;
		public List<(MCSymbol label, Operation operation)> mOperations = new .() ~ delete _;
	}

	/// What the prologue has done up to some place.
	class State
	{
		const uint32 cIsFunctionStart = 4;

		readonly Function mFunction;
		public MCRegister mFrameRegister;
		public uint32 mFrameOffset;
		public uint32 mOffset;
		public uint32 mLocalSize;
		public uint32 mSavedRegSize;
		public uint32 mOffsetBeforeAlign;
		public uint32 mAlignment;
		public List<(MCRegister register, uint32 offset)> mSavedRegs = new .() ~ delete _;

		public this(Function func)
		{
			mFunction = func;
		}

		static void PrintRegister(String text, MCRegister register)
		{
			switch (register)
			{
			case X86.EAX: text.Append("$eax");
			case X86.EBX: text.Append("$ebx");
			case X86.ECX: text.Append("$ecx");
			case X86.EDX: text.Append("$edx");
			case X86.EDI: text.Append("$edi");
			case X86.ESI: text.Append("$esi");
			case X86.ESP: text.Append("$esp");
			case X86.EBP: text.Append("$ebp");
			case X86.EIP: text.Append("$eip");
			default: text.AppendF("${}", X86MCTargetDesc.GetCodeViewRegNum(register));
			}
		}

		public void EmitRecord(MCStreamer streamer, MCSymbol label)
		{
			// A program that computes the registers of the caller. $T0 is what the addresses of local variables are relative to, so it is the aligned stack
			// pointer if there is one. Without a frame register the debugger searches for the return address.
			let program = scope String();
			let cfa = (mAlignment == 0) ? "$T0" : "$T1";
			if (mFrameRegister != 0)
			{
				program.Append(cfa, " ");
				PrintRegister(program, mFrameRegister);
				program.AppendF(" {} + = ", mFrameOffset);
				if (mAlignment != 0)
					program.AppendF("$T0 {} {} - {} @ = ", cfa, mOffsetBeforeAlign, mAlignment);
			}
			else
				program.Append(cfa, " .raSearch = ");
			program.AppendF("$eip {} ^ = $esp {} 4 + = ", cfa, cfa);
			for (let (register, offset) in mSavedRegs)
			{
				PrintRegister(program, register);
				program.AppendF(" {} {} - ^ = ", cfa, offset);
			}
			let programOffset = streamer.mContext.CodeView.AddString(program);

			streamer.EmitAbsoluteSymbolDiff(label, mFunction.mBegin, 4);
			streamer.EmitAbsoluteSymbolDiff(mFunction.mEnd, label, 4);
			streamer.EmitInt32(mLocalSize);
			streamer.EmitInt32(mFunction.mParamsSize);
			streamer.EmitInt32(0); // the maximal size of the stack, like MSVC
			streamer.EmitInt32(programOffset);
			streamer.EmitAbsoluteSymbolDiff(mFunction.mPrologueEnd, label, 2);
			streamer.EmitInt16((.)mSavedRegSize);
			streamer.EmitInt32((label == mFunction.mBegin) ? cIsFunctionStart : 0);
		}
	}

	Dictionary<MCSymbol, Function> mFunctions = new .() ~ DeleteDictionaryAndValues!(_);
	/// The function between .cv_fpo_proc and .cv_fpo_endproc.
	Function mCurrent ~ delete _;

	public this(MCStreamer streamer) : base(streamer)
	{
	}

	MCContext Context => mStreamer.mContext;

	MCSymbol EmitLabel()
	{
		let label = Context.CreateTempSymbol("cfi");
		mStreamer.EmitLabel(label);
		return label;
	}

	bool CheckInPrologue(char8* location)
	{
		if ((mCurrent != null) && (mCurrent.mPrologueEnd == null))
			return true;
		Context.ReportError("directive must appear between .cv_fpo_proc and .cv_fpo_endprologue", location);
		return false;
	}

	void Add(Operation operation, char8* location)
	{
		if (CheckInPrologue(location))
			mCurrent.mOperations.Add((EmitLabel(), operation));
	}

	public override void EmitFPOProc(MCSymbol symbol, uint32 paramsSize, char8* location = null)
	{
		if (mCurrent != null)
		{
			Context.ReportError("opening new .cv_fpo_proc before closing previous frame", location);
			return;
		}
		mCurrent = new .() { mSymbol = symbol, mBegin = EmitLabel(), mParamsSize = paramsSize };
	}

	public override void EmitFPOEndProc(char8* location = null)
	{
		if (mCurrent == null)
		{
			Context.ReportError(".cv_fpo_endproc must appear after .cv_proc", location);
			return;
		}
		if (mCurrent.mPrologueEnd == null)
		{
			if (!mCurrent.mOperations.IsEmpty)
			{
				Context.ReportError("missing .cv_fpo_endprologue", location);
				mCurrent.mOperations.Clear();
			}
			mCurrent.mPrologueEnd = mCurrent.mBegin;
		}
		mCurrent.mEnd = EmitLabel();
		if (!mFunctions.TryAdd(mCurrent.mSymbol, mCurrent))
			delete mCurrent;
		mCurrent = null;
	}

	public override void EmitFPOEndPrologue(char8* location = null)
	{
		if (CheckInPrologue(location))
			mCurrent.mPrologueEnd = EmitLabel();
	}

	public override void EmitFPOPushReg(MCRegister register, char8* location = null) => Add(.PushReg(register), location);
	public override void EmitFPOSetFrame(MCRegister register, char8* location = null) => Add(.SetFrame(register), location);
	public override void EmitFPOStackAlloc(uint32 size, char8* location = null) => Add(.StackAlloc(size), location);

	public override void EmitFPOStackAlign(uint32 alignment, char8* location = null)
	{
		if (!CheckInPrologue(location))
			return;
		for (let entry in mCurrent.mOperations)
		{
			if (entry.operation case .SetFrame)
			{
				Add(.StackAlign(alignment), location);
				return;
			}
		}
		Context.ReportError("a frame register must be established before aligning the stack", location);
	}

	public override void EmitFPOData(MCSymbol symbol, char8* location = null)
	{
		if (!mFunctions.TryGetValue(symbol, let func))
		{
			Context.ReportError(scope $"no FPO data found for symbol {symbol.mName}", location);
			return;
		}
		let begin = Context.CreateTempSymbol();
		let end = Context.CreateTempSymbol();
		mStreamer.EmitInt32(CodeViewContext.cFrameData);
		mStreamer.EmitAbsoluteSymbolDiff(end, begin, 4);
		mStreamer.EmitLabel(begin);
		mStreamer.EmitValue(MCSymbolRefExpr.Create(func.mSymbol, Context, X86.S_COFF_IMGREL), 4);
		let state = scope State(func);
		state.EmitRecord(mStreamer, func.mBegin);
		for (let (label, operation) in func.mOperations)
		{
			switch (operation)
			{
			case .PushReg(let register):
				state.mOffset += 4;
				state.mSavedRegSize += 4;
				state.mSavedRegs.Add((register, state.mOffset));
			case .SetFrame(let register):
				state.mFrameRegister = register;
				state.mFrameOffset = state.mOffset;
			case .StackAlign(let alignment):
				state.mOffsetBeforeAlign = state.mOffset;
				state.mAlignment = alignment;
			case .StackAlloc(let size):
				state.mOffset += size;
				state.mLocalSize += size;
				// This does not matter when there is a frame register.
				if (state.mFrameRegister != 0)
					continue;
			}
			state.EmitRecord(mStreamer, label);
		}
		mStreamer.EmitValueToAlignment(4);
		mStreamer.EmitLabel(end);
	}
}
