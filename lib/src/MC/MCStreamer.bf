// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/MC/MCStreamer.cpp
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;
using BeefLLVM.Support;

namespace BeefLLVM.MC;

enum MCSymbolAttr
{
	case Global, Weak, Local, Hidden, Internal, Protected, TypeFunction, TypeIndFunction, TypeObject, TypeTLS, TypeCommon, TypeNoType,
		TypeGnuUniqueObject;
}

/// Receives the contents of an output file: section by section, labels, data, instructions and unwind information.
/// MCAsmStreamer writes assembly text, MCObjectStreamer an ELF object. Registers of the CFI methods are DWARF numbers,
/// see MCRegisterInfo.GetDwarfRegNum. Errors end up in MCContext.Errors.
abstract class MCStreamer
{
	public MCContext mContext;
	/// Null before the first SwitchSection or InitSections.
	public MCSection mCurrentSection;
	/// The longest no-op for the padding of code, which depends on the processor of the function, or 0 for the default of the backend.
	public uint8 mMaxNopSize;
	/// The mode of the processor that the source asks for, see MCInst.mMode.
	public uint8 mMode;
	/// Whether padding may precede instructions now.
	public bool mAllowsAutoPadding;
	/// The one before the last SwitchSection.
	public MCSection mPreviousSection;
	public uint32 mCurrentSubsection;
	public uint32 mPreviousSubsection;
	List<(MCSection current, uint32 currentSub, MCSection previous, uint32 previousSub)> mSectionStack = new .() ~ delete _;
	protected List<MCDwarfFrameInfo> mFrames = new .() ~ DeleteContainerAndItems!(_);
	/// The frames between .cfi_startproc and .cfi_endproc, which nest if they are in different sections.
	List<(MCDwarfFrameInfo frame, MCSection section)> mOpenFrames = new .() ~ delete _;

	protected this(MCContext context)
	{
		mContext = context;
		mMode = context.mDefaultMode;
	}

	/// Starts the file in .text. Call this first.
	public abstract void InitSections();
	/// Emits what is left. Call this last.
	public virtual void Finish()
	{
		if (!mOpenFrames.IsEmpty)
			mContext.ReportError("Unfinished frame!", mEndLocation);
	}
	/// Where the assembly source ends
	public char8* mEndLocation;

	/// Whether the output has comments that explain it.
	public virtual bool IsVerboseAsm => false;
	/// Changes the mode, which directive stands for in assembly.
	public virtual void EmitMode(uint8 mode, StringView directive) => mMode = mode;
	/// Tells the assembler which syntax follows, unless it is the usual one.
	public virtual void EmitSyntaxDirective()
	{
	}
	/// Whether comments have the bytes of instructions.
	public virtual bool ShowsEncoding => false;
	/// Adds a comment to the end of the next line that is written. endsLine is false if more text follows.
	public virtual void AddComment(StringView text, bool endsLine = true)
	{
	}
	/// Ends a line that consists of the comments so far.
	/// Repeats a comment of the source behind the next statement.
	public virtual void AddExplicitComment(StringView text)
	{
	}
	public virtual void AddBlankLine()
	{
	}
	/// Writes a line with a comment, even if the output is not verbose.
	public virtual void EmitRawComment(StringView text, bool hasTab = true)
	{
	}

	/// Asks for a relocation with that name at offset. expr is what it refers to, or null.
	public abstract void EmitRelocDirective(MCExpr offset, StringView name, MCExpr expr, char8* location);

	/// Adds count bytes of instructions without effect, none longer than size, or as long as they may be if it is 0.
	public virtual void EmitNops(int count, int size, char8* location)
	{
		mContext.mErrorLocation = location;
		mContext.ReportError("'.nops' is not supported in assembly output");
		mContext.mErrorLocation = null;
	}

	/// Writes text into the output that nobody has looked at.
	public virtual void EmitRawText(StringView text)
	{
	}

	/// Where the values of symbols come from, null if the output is text.
	public virtual MCAssembler Assembler => null;

	public virtual void SwitchSection(MCSection section, uint32 subsection = 0)
	{
		mPreviousSection = mCurrentSection;
		mPreviousSubsection = mCurrentSubsection;
		if ((section == mCurrentSection) && (subsection == mCurrentSubsection))
			return;
		ChangeSection(section, subsection);
		mCurrentSection = section;
		mCurrentSubsection = subsection;
	}

	protected virtual void ChangeSection(MCSection section, uint32 subsection)
	{
	}

	/// Remembers the current section for PopSection.
	public void PushSection() => mSectionStack.Add((mCurrentSection, mCurrentSubsection, mPreviousSection, mPreviousSubsection));
	/// Returns false if there is no such section.
	public virtual bool PopSection() => PopSectionStack().hasSection;

	/// Goes back to the remembered section and returns it.
	protected (bool hasSection, MCSection section, uint32 subsection) PopSectionStack()
	{
		if (mSectionStack.IsEmpty)
			return (false, null, 0);
		let (current, currentSub, previous, previousSub) = mSectionStack.PopBack();
		if ((current != null) && ((current != mCurrentSection) || (currentSub != mCurrentSubsection)))
		{
			ChangeSection(current, currentSub);
			mCurrentSection = current;
			mCurrentSubsection = currentSub;
		}
		mPreviousSection = previous;
		mPreviousSubsection = previousSub;
		return (true, current, currentSub);
	}

	protected virtual void VisitUsedSymbol(MCSymbol symbol)
	{
	}

	protected void VisitUsedExpr(MCExpr expr)
	{
		switch (expr.mKind)
		{
		case .Constant, .Register:
		case .Binary:
			VisitUsedExpr(((MCBinaryExpr)expr).mLHS);
			VisitUsedExpr(((MCBinaryExpr)expr).mRHS);
		case .SymbolRef:
			VisitUsedSymbol(((MCSymbolRefExpr)expr).mSymbol);
		case .Unary:
			VisitUsedExpr(((MCUnaryExpr)expr).mExpr);
		}
	}

	/// Defines symbol here.
	public virtual void EmitLabel(MCSymbol symbol)
	{
		symbol.RedefineIfPossible();
		if (symbol.IsDefined || symbol.IsVariable)
		{
			mContext.ReportError(scope $"symbol '{symbol.mName}' is already defined");
			return;
		}
		if (mCurrentSection == null)
			Runtime.FatalError(scope $"cannot emit label {symbol.mName} before a section is set");
		symbol.mFragment = mCurrentSection.mLast;
		symbol.mOffset = 0;
	}

	/// Makes symbol a name for value: .set
	public virtual void EmitAssignment(MCSymbol symbol, MCExpr value)
	{
		VisitUsedExpr(value);
		symbol.SetVariableValue(value);
	}

	/// Makes symbol a name for target if the output has target.
	public abstract void EmitConditionalAssignment(MCSymbol symbol, MCSymbolRefExpr target);

	public abstract void EmitSymbolAttribute(MCSymbol symbol, MCSymbolAttr attribute);
	/// Sets the size in the symbol table.
	public abstract void EmitELFSize(MCSymbol symbol, MCExpr value);
	/// Reserves zeroed space the linker merges with that of common symbols of the same name.
	public abstract void EmitCommonSymbol(MCSymbol symbol, uint64 size, uint64 alignment);
	/// Makes alias another name for target that makes the reference weak if there is no other: .weakref
	public abstract void EmitWeakReference(MCSymbol alias, MCSymbol target);
	/// Gives symbol a name with a version, like foo@V1. keepsOriginal tells whether the object also has it without the version.
	public abstract void EmitSymver(MCSymbol symbol, StringView name, bool keepsOriginal);

	/// A common symbol that is not visible outside of the object.
	public virtual void EmitLocalCommonSymbol(MCSymbol symbol, uint64 size, uint64 alignment)
	{
		EmitSymbolAttribute(symbol, .Local);
		EmitCommonSymbol(symbol, size, alignment);
	}

	public abstract void EmitBytes(Span<uint8> data);
	/// The same for binary data, which text shows as a grid of hexadecimal bytes.
	public virtual void EmitBinaryData(Span<uint8> data) => EmitBytes(data);
	public void EmitBytes(StringView data) => EmitBytes(Span<uint8>((.)data.Ptr, data.Length));

	/// Emits the low size bytes of value.
	public virtual void EmitIntValue(uint64 value, int size)
	{
		if ((size < 1) || (size > 8) || (!MathExtras.IsUIntN(size * 8, value) && !MathExtras.IsIntN(size * 8, (.)value)))
			Runtime.FatalError(scope $"the value {value} does not fit in {size} bytes");
		uint8[8] bytes = ?;
		for (int i < size)
			bytes[i] = (uint8)(value >> (i * 8));
		EmitBytes(Span<uint8>(&bytes, size));
	}

	/// Emits a value that text shows as a hexadecimal number with all its digits.
	public virtual void EmitIntValueInHex(uint64 value, int size) => EmitIntValue(value, size);

	public void EmitInt8(uint64 value) => EmitIntValue(value, 1);
	public void EmitInt16(uint64 value) => EmitIntValue(value, 2);
	public void EmitInt32(uint64 value) => EmitIntValue(value, 4);
	public void EmitInt64(uint64 value) => EmitIntValue(value, 8);

	/// Emits value in size bytes, as a relocation if necessary.
	public abstract void EmitValue(MCExpr value, int size);
	public void EmitSymbolValue(MCSymbol symbol, int size) => EmitValue(MCSymbolRefExpr.Create(symbol, mContext), size);
	/// Emits the distance hi - lo.
	public void EmitAbsoluteSymbolDiff(MCSymbol hi, MCSymbol lo, int size) => EmitValue(MCBinaryExpr.CreateSub(hi, lo, mContext), size);

	public abstract void EmitULEB128Value(MCExpr value);
	public abstract void EmitSLEB128Value(MCExpr value);

	/// With zeros at the end if there are fewer bytes than asked for.
	public void EmitULEB128IntValue(uint64 value, int minBytes = 0)
	{
		let bytes = scope List<uint8>();
		LEB128.EncodeULEB128(value, bytes, minBytes);
		EmitBytes((Span<uint8>)bytes);
	}

	public void EmitSLEB128IntValue(int64 value)
	{
		let bytes = scope List<uint8>();
		LEB128.EncodeSLEB128(value, bytes);
		EmitBytes((Span<uint8>)bytes);
	}

	/// Emits numBytes times value: .space
	public abstract void EmitFill(MCExpr numBytes, uint8 value);

	public void EmitFill(uint64 numBytes, uint8 value)
	{
		if (numBytes != 0)
			EmitFill(MCConstantExpr.Create((.)numBytes, mContext), value);
	}

	public void EmitZeros(uint64 numBytes) => EmitFill(numBytes, 0);

	/// Emits numValues times the low four bytes of value extended to size bytes: .fill
	public abstract void EmitFill(MCExpr numValues, int size, int64 value);

	/// Pads with fill until the offset is a multiple of alignment, unless that takes more than maxBytesToEmit.
	public abstract void EmitValueToAlignment(uint64 alignment, int64 fill = 0, int fillLength = 1, uint64 maxBytesToEmit = 0);
	/// Pads with instructions without effect.
	public abstract void EmitCodeAlignment(uint64 alignment, uint64 maxBytesToEmit = 0);
	/// Emits value until offset in the section is reached: .org
	public abstract void EmitValueToOffset(MCExpr offset, uint8 value);

	public abstract void EmitFileDirective(StringView fileName);
	/// Adds text to the .comment section.
	public abstract void EmitIdent(StringView text);
	/// Asks for a list of the symbols whose addresses matter, which EmitAddrsigSymbol fills.
	public abstract void EmitAddrsig();
	public abstract void EmitAddrsigSymbol(MCSymbol symbol);
	/// Tells the linker how often one function calls another.
	public abstract void EmitCGProfileEntry(MCSymbol from, MCSymbol to, uint64 count);
	public abstract void EmitInstruction(MCInst instruction);

	/// Returns the label CFI instructions refer to for the current location, null if there is none.
	protected virtual MCSymbol EmitCFILabel() => null;
	protected abstract void EmitCFIStartProcImpl(MCDwarfFrameInfo frame);
	protected abstract void EmitCFIEndProcImpl(MCDwarfFrameInfo frame);

	/// Starts the unwind information of a function. isSimple leaves out the initial instructions of the target.
	public void EmitCFIStartProc(bool isSimple = false)
	{
		if (!mOpenFrames.IsEmpty && (mOpenFrames.Back.section == mCurrentSection))
		{
			mContext.ReportError("starting new .cfi frame before finishing the previous one");
			return;
		}
		let frame = new MCDwarfFrameInfo();
		frame.mIsSimple = isSimple;
		mFrames.Add(frame);
		mOpenFrames.Add((frame, mCurrentSection));
		EmitCFIStartProcImpl(frame);
	}

	public void EmitCFIEndProc()
	{
		if (let frame = GetCurrentFrame())
		{
			EmitCFIEndProcImpl(frame);
			mOpenFrames.PopBack();
		}
	}

	/// Whether a function with unwind information is open.
	public bool HasActiveFrame => !mOpenFrames.IsEmpty;

	MCDwarfFrameInfo GetCurrentFrame()
	{
		if (!mOpenFrames.IsEmpty)
			return mOpenFrames.Back.frame;
		mContext.ReportError("this directive must appear between .cfi_startproc and .cfi_endproc directives");
		return null;
	}

	protected virtual void EmitCFIInstruction(MCCFIInstruction instruction)
	{
		instruction.mLabel = EmitCFILabel();
		if (let frame = GetCurrentFrame())
			frame.mInstructions.Add(instruction);
		else
			delete instruction;
	}

	/// Emits a copy of an instruction.
	public void EmitCFI(MCCFIInstruction instruction)
	{
		let copy = new MCCFIInstruction(instruction.mOperation);
		copy.mRegister = instruction.mRegister;
		copy.mRegister2 = instruction.mRegister2;
		copy.mOffset = instruction.mOffset;
		copy.mCFILabel = instruction.mCFILabel;
		if (instruction.mBytes != null)
			copy.mBytes = new List<uint8>(instruction.mBytes.GetEnumerator());
		EmitCFIInstruction(copy);
	}

	public void EmitCFIDefCfa(int register, int64 offset) => EmitCFIInstruction(new .(.DefCfa) { mRegister = register, mOffset = offset });
	public void EmitCFIDefCfaOffset(int64 offset) => EmitCFIInstruction(new .(.DefCfaOffset) { mOffset = offset });
	public void EmitCFIAdjustCfaOffset(int64 adjustment) => EmitCFIInstruction(new .(.AdjustCfaOffset) { mOffset = adjustment });
	public void EmitCFIDefCfaRegister(int register) => EmitCFIInstruction(new .(.DefCfaRegister) { mRegister = register });
	public void EmitCFIOffset(int register, int64 offset) => EmitCFIInstruction(new .(.Offset) { mRegister = register, mOffset = offset });
	public void EmitCFIRelOffset(int register, int64 offset) => EmitCFIInstruction(new .(.RelOffset) { mRegister = register, mOffset = offset });
	public void EmitCFIValOffset(int register, int64 offset) => EmitCFIInstruction(new .(.ValOffset) { mRegister = register, mOffset = offset });
	public void EmitCFIRememberState() => EmitCFIInstruction(new .(.RememberState));
	public void EmitCFIRestoreState() => EmitCFIInstruction(new .(.RestoreState));
	public void EmitCFISameValue(int register) => EmitCFIInstruction(new .(.SameValue) { mRegister = register });
	public void EmitCFIRestore(int register) => EmitCFIInstruction(new .(.Restore) { mRegister = register });
	public void EmitCFIUndefined(int register) => EmitCFIInstruction(new .(.Undefined) { mRegister = register });
	public void EmitCFIRegister(int register1, int register2) =>
		EmitCFIInstruction(new .(.Register) { mRegister = register1, mRegister2 = register2 });
	public void EmitCFIWindowSave() => EmitCFIInstruction(new .(.WindowSave));
	public void EmitCFIDefAspaceCfa(int register, int64 offset, int64 addressSpace) =>
		EmitCFIInstruction(new .(.DefAspaceCfa) { mRegister = register, mOffset = offset, mRegister2 = (.)addressSpace });
	/// Defines symbol in the unwind information, at the instruction that comes next.
	public void EmitCFILabelDirective(MCSymbol symbol) => EmitCFIInstruction(new .(.Label) { mCFILabel = symbol });
	public void EmitCFIGnuArgsSize(int64 size) => EmitCFIInstruction(new .(.GnuArgsSize) { mOffset = size });

	/// Emits the bytes of a CFI instruction as they are.
	public void EmitCFIEscape(Span<uint8> bytes)
	{
		let instruction = new MCCFIInstruction(.Escape);
		instruction.mBytes = new List<uint8>();
		instruction.mBytes.AddRange(bytes);
		EmitCFIInstruction(instruction);
	}

	/// encoding is a combination of the DW_EH_PE_ constants of MCDwarf.
	public virtual void EmitCFIPersonality(MCSymbol symbol, int encoding)
	{
		if (let frame = GetCurrentFrame())
		{
			frame.mPersonality = symbol;
			frame.mPersonalityEncoding = (.)encoding;
		}
	}

	public virtual void EmitCFILsda(MCSymbol symbol, int encoding)
	{
		if (let frame = GetCurrentFrame())
		{
			frame.mLsda = symbol;
			frame.mLsdaEncoding = (.)encoding;
		}
	}

	public virtual void EmitCFISignalFrame()
	{
		if (let frame = GetCurrentFrame())
			frame.mIsSignalFrame = true;
	}

	public virtual void EmitCFIReturnColumn(int register)
	{
		if (let frame = GetCurrentFrame())
			frame.mRAReg = (.)register;
	}
}
