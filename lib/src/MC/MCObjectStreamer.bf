// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/MC/{MCObjectStreamer,MCELFStreamer}.cpp
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;
using BeefLLVM.Support;

namespace BeefLLVM.MC;

/// Assembles an ELF object.
class MCObjectStreamer : MCStreamer
{
	public MCAssembler mAssembler ~ delete _;
	bool mSeenIdent;

	/// Takes ownership of assembler.
	public this(MCAssembler assembler) : base(assembler.mContext)
	{
		mAssembler = assembler;
	}

	public override MCAssembler Assembler => mAssembler;

	/// The last fragment of the current section, which never has a tail.
	MCFragment CurrentFragment
	{
		get
		{
			if (mCurrentSection == null)
				Runtime.FatalError("cannot emit contents before a section is set");
			return mCurrentSection.mLast;
		}
	}

	void NewFragment()
	{
		let last = mCurrentSection.mLast;
		let fragment = new:(mContext.mAlloc) MCFragment();
		fragment.mParent = mCurrentSection;
		fragment.mLayoutOrder = last.mLayoutOrder + 1;
		fragment.mContentStart = mCurrentSection.mContents.Count;
		fragment.mFixupStart = (.)mCurrentSection.mFixups.Count;
		last.mNext = fragment;
		mCurrentSection.mLast = fragment;
	}

	/// Adds a fixup at the end of the current fragment.
	void AddFixup(MCFixup fixup)
	{
		var fixup;
		let fragment = CurrentFragment;
		fixup.mOffset += fragment.mFixedSize;
		mCurrentSection.mFixups.Add(fixup);
		fragment.mFixupCount++;
	}

	protected override void VisitUsedSymbol(MCSymbol symbol) => mAssembler.RegisterSymbol(symbol);

	public override void InitSections()
	{
		SwitchSection(mContext.ObjectFileInfo.TextSection);
		EmitCodeAlignment(MCObjectFileInfo.cTextSectionAlignment);
	}

	protected override void ChangeSection(MCSection section)
	{
		mContext.mDwarfLocSeen = false;
		if (section.mGroup != null)
			mAssembler.RegisterSymbol(section.mGroup);
		if ((section.mFlags & ELF.SHF_GNU_RETAIN) != 0)
			mAssembler.mWriter.mSeenGnuAbi = true;
		if (mAssembler.RegisterSection(section))
			mAssembler.RegisterSymbol(section.mBegin);
	}

	public override void EmitLabel(MCSymbol symbol)
	{
		let errorCount = mContext.Errors.Length;
		base.EmitLabel(symbol);
		if (mContext.Errors.Length != errorCount)
			return;
		mAssembler.RegisterSymbol(symbol);
		symbol.mOffset = (.)symbol.mFragment.mFixedSize;
		if ((mCurrentSection.mFlags & ELF.SHF_TLS) != 0)
			symbol.mType = .TLS;
	}

	public override void EmitAssignment(MCSymbol symbol, MCExpr value)
	{
		mAssembler.RegisterSymbol(symbol);
		base.EmitAssignment(symbol, value);
	}

	/// The more specific of two types.
	static ELF.SymbolType CombineSymbolTypes(ELF.SymbolType type1, ELF.SymbolType type2)
	{
		for (let type in ELF.SymbolType[?](.NoType, .Object, .Func, .GNUIFunc, .TLS))
		{
			if (type1 == type)
				return type2;
			if (type2 == type)
				return type1;
		}
		return type2;
	}

	public override void EmitSymbolAttribute(MCSymbol symbol, MCSymbolAttr attribute)
	{
		mAssembler.RegisterSymbol(symbol);
		mixin SetType(ELF.SymbolType type)
		{
			symbol.mType = CombineSymbolTypes(symbol.mType, type);
		}

		switch (attribute)
		{
		case .Global, .Local:
			let binding = (attribute == .Global) ? ELF.Binding.Global : ELF.Binding.Local;
			if (symbol.IsBindingSet && (symbol.Binding != binding))
				mContext.ReportError(scope $"{symbol.mName} changed binding to STB_{(attribute == .Global) ? "GLOBAL" : "LOCAL"}");
			symbol.Binding = binding;
		case .Weak:
			symbol.Binding = .Weak;
		case .Hidden: symbol.mVisibility = .Hidden;
		case .Internal: symbol.mVisibility = .Internal;
		case .Protected: symbol.mVisibility = .Protected;
		case .TypeFunction: SetType!(ELF.SymbolType.Func);
		case .TypeIndFunction:
			SetType!(ELF.SymbolType.GNUIFunc);
			mAssembler.mWriter.mSeenGnuAbi = true;
		case .TypeObject, .TypeCommon: SetType!(ELF.SymbolType.Object);
		case .TypeTLS: SetType!(ELF.SymbolType.TLS);
		case .TypeNoType: SetType!(ELF.SymbolType.NoType);
		case .TypeGnuUniqueObject:
			SetType!(ELF.SymbolType.Object);
			symbol.Binding = .GNUUnique;
			mAssembler.mWriter.mSeenGnuAbi = true;
		}
	}

	public override void EmitELFSize(MCSymbol symbol, MCExpr value) => symbol.mSize = value;

	public override void EmitCommonSymbol(MCSymbol symbol, uint64 size, uint64 alignment)
	{
		mAssembler.RegisterSymbol(symbol);
		if (!symbol.IsBindingSet)
			symbol.Binding = .Global;
		symbol.mType = .Object;
		if (symbol.Binding == .Local)
		{
			PushSection();
			SwitchSection(mContext.ObjectFileInfo.BSSSection);
			EmitValueToAlignment(alignment);
			EmitLabel(symbol);
			EmitZeros(size);
			PopSection();
		}
		else if (!symbol.DeclareCommon(size, alignment))
			mContext.ReportError(scope $"Symbol: {symbol.mName} redeclared as different type");
		symbol.mSize = MCConstantExpr.Create((.)size, mContext);
	}

	public override void EmitWeakReference(MCSymbol alias, MCSymbol target)
	{
		if (alias.IsDefined)
		{
			mContext.ReportError(scope $"symbol '{alias.mName}' is already defined");
			return;
		}
		alias.SetVariableValue(MCSymbolRefExpr.Create(target, mContext));
		alias.mIsWeakref = true;
		mAssembler.mWriter.mWeakrefs.Add(alias);
	}

	public override void EmitBytes(Span<uint8> data)
	{
		MCDwarfLineEntry.Make(this, mCurrentSection);
		CurrentFragment.mFixedSize += (.)data.Length;
		mCurrentSection.mContents.AddRange(data);
	}

	public override void EmitValue(MCExpr value, int size)
	{
		VisitUsedExpr(value);
		MCDwarfLineEntry.Make(this, mCurrentSection);
		if (value.EvaluateAsAbsolute(let intValue, mAssembler))
		{
			if (!MathExtras.IsUIntN(8 * size, (.)intValue) && !MathExtras.IsIntN(8 * size, intValue))
			{
				mContext.ReportError(scope $"value evaluated as {intValue} is out of range.");
				return;
			}
			EmitIntValue((.)intValue, size);
			return;
		}
		AddFixup(.(0, value, FixupKind.GetDataKindForSize(size)));
		uint8[8] zeros = .();
		EmitBytes(Span<uint8>(&zeros, size));
	}

	void EmitLEBFragment(MCExpr value, bool isSigned)
	{
		VisitUsedExpr(value);
		let fragment = CurrentFragment;
		fragment.mKind = .LEB;
		fragment.mExpr = value;
		fragment.mIsSigned = isSigned;
		NewFragment();
	}

	public override void EmitULEB128Value(MCExpr value)
	{
		if (value.EvaluateAsAbsolute(let intValue, mAssembler))
			EmitULEB128IntValue((.)intValue);
		else
			EmitLEBFragment(value, false);
	}

	public override void EmitSLEB128Value(MCExpr value)
	{
		if (value.EvaluateAsAbsolute(let intValue, mAssembler))
			EmitSLEB128IntValue(intValue);
		else
			EmitLEBFragment(value, true);
	}

	void EmitRepeated(MCFragment.Kind kind, MCExpr expr, int64 value, int valueSize)
	{
		VisitUsedExpr(expr);
		let fragment = CurrentFragment;
		fragment.mKind = kind;
		fragment.mExpr = expr;
		fragment.mValue = value;
		fragment.mValueSize = (.)valueSize;
		NewFragment();
	}

	public override void EmitFill(MCExpr numBytes, uint8 value) => EmitRepeated(.Fill, numBytes, value, 1);

	public override void EmitFill(MCExpr numValues, int size, int64 value)
	{
		if ((size < 1) || (size > 8))
			Runtime.FatalError(scope $"cannot fill with values of {size} bytes");
		EmitRepeated(.Fill, numValues, (size >= 4) ? (int64)(uint32)value : (value & ((1L << (size * 8)) - 1)), size);
	}

	public override void EmitValueToAlignment(uint64 alignment, int64 fill = 0, int fillLength = 1, uint64 maxBytesToEmit = 0)
	{
		if (!MathExtras.IsPowerOf2(alignment))
			Runtime.FatalError(scope $"alignment {alignment} is not a power of 2");
		let fragment = CurrentFragment;
		fragment.mKind = .Align;
		fragment.mAlignment = alignment;
		fragment.mValue = fill;
		fragment.mValueSize = (.)fillLength;
		fragment.mMaxBytesToEmit = (maxBytesToEmit != 0) ? maxBytesToEmit : alignment;
		NewFragment();
		mCurrentSection.EnsureMinAlignment(alignment);
	}

	public override void EmitCodeAlignment(uint64 alignment, uint64 maxBytesToEmit = 0)
	{
		CurrentFragment.mEmitNops = true;
		CurrentFragment.mMaxNopSize = mMaxNopSize;
		EmitValueToAlignment(alignment, 0, 1, maxBytesToEmit);
	}

	public override void EmitValueToOffset(MCExpr offset, uint8 value) => EmitRepeated(.Org, offset, value, 1);

	public override void EmitFileDirective(StringView fileName) => mAssembler.mWriter.AddFileName(fileName);

	public override void EmitIdent(StringView text)
	{
		PushSection();
		SwitchSection(mContext.GetELFSection(".comment", ELF.SHT_PROGBITS, ELF.SHF_MERGE | ELF.SHF_STRINGS, 1));
		if (!mSeenIdent)
			EmitInt8(0);
		mSeenIdent = true;
		EmitBytes(text);
		EmitInt8(0);
		PopSection();
	}

	List<(MCSymbol mFrom, MCSymbol mTo, uint64 mCount)> mCGProfile = new .() ~ delete _;

	public override void EmitCGProfileEntry(MCSymbol from, MCSymbol to, uint64 count) => mCGProfile.Add((from, to, count));

	/// The functions stand in relocations without effect.
	void FinalizeCGProfile()
	{
		if (mCGProfile.IsEmpty)
			return;
		void AddFunction(MCSymbol symbol)
		{
			if (symbol.IsUndefined && symbol.mName.StartsWith(mContext.mAsmInfo.mPrivateGlobalPrefix))
			{
				mContext.ReportError(scope $"Reference to undefined temporary symbol `{symbol.mName}`");
				return;
			}
			let expr = MCSymbolRefExpr.Create(symbol, mContext);
			VisitUsedExpr(expr);
			AddFixup(.(0, expr, FixupKind.FirstLiteralRelocationKind));
		}
		PushSection();
		SwitchSection(mContext.GetELFSection(".llvm.call-graph-profile", ELF.SHT_LLVM_CALL_GRAPH_PROFILE, ELF.SHF_EXCLUDE, 8));
		for (let entry in mCGProfile)
		{
			AddFunction(entry.mFrom);
			AddFunction(entry.mTo);
			EmitIntValue(entry.mCount, 8);
		}
		PopSection();
	}

	public override void EmitInstruction(MCInst instruction)
	{
		for (int i = instruction.NumOperands - 1; i >= 0; i--)
		{
			if (instruction[i].IsExpr)
				VisitUsedExpr(instruction[i].Expr);
		}
		MCDwarfLineEntry.Make(this, mCurrentSection);
		let bytes = scope List<uint8>();
		let fixups = scope List<MCFixup>();
		mAssembler.mEmitter.EncodeInstruction(instruction, bytes, fixups);
		if (!mAssembler.mBackend.MayNeedRelaxation(instruction))
		{
			for (let fixup in fixups)
				AddFixup(fixup);
			EmitBytes((Span<uint8>)bytes);
			return;
		}
		let fragment = CurrentFragment;
		fragment.mKind = .Relaxable;
		fragment.mInst = new:(mContext.mAlloc) MCInst();
		fragment.mInst.CopyFrom(instruction);
		fragment.SetTail(bytes, fixups);
		NewFragment();
	}

	protected override MCSymbol EmitCFILabel()
	{
		let label = mContext.CreateTempSymbol("cfi");
		EmitLabel(label);
		return label;
	}

	protected override void EmitCFIStartProcImpl(MCDwarfFrameInfo frame)
	{
		frame.mBegin = mContext.CreateTempSymbol();
		EmitLabel(frame.mBegin);
	}

	protected override void EmitCFIEndProcImpl(MCDwarfFrameInfo frame)
	{
		frame.mEnd = mContext.CreateTempSymbol();
		EmitLabel(frame.mEnd);
	}

	public override void EmitDwarfLocDirective(MCDwarfLoc loc, StringView fileName = "", StringView comment = "")
	{
		// Of two directives in a row, the first one gets an entry, too.
		MCDwarfLineEntry.Make(this, mCurrentSection);
		base.EmitDwarfLocDirective(loc, fileName, comment);
	}

	/// Emits the opcodes for a row of a line table that is lineDelta after the one at lastLabel, or the first one if that is null.
	/// A lineDelta of int64.MaxValue ends the sequence.
	public void EmitDwarfAdvanceLineAddr(int64 lineDelta, MCSymbol lastLabel, MCSymbol label)
	{
		let bytes = scope List<uint8>();
		if (lastLabel == null)
		{
			let pointerSize = mContext.mAsmInfo.mCodePointerSize;
			EmitInt8(Dwarf.DW_LNS_extended_op);
			EmitULEB128IntValue((.)pointerSize + 1);
			EmitInt8(Dwarf.DW_LNE_set_address);
			EmitSymbolValue(label, pointerSize);
			MCDwarfLineAddr.Encode(mContext, lineDelta, 0, bytes);
			EmitBytes((Span<uint8>)bytes);
			return;
		}
		if (!label.IsVariable && !lastLabel.IsVariable && (label.mFragment != null) && (label.mFragment == lastLabel.mFragment))
		{
			MCDwarfLineAddr.Encode(mContext, lineDelta, label.mOffset - lastLabel.mOffset, bytes);
			EmitBytes((Span<uint8>)bytes);
			return;
		}
		let fragment = CurrentFragment;
		fragment.mKind = .DwarfLine;
		fragment.mExpr = MCBinaryExpr.CreateSub(label, lastLabel, mContext);
		fragment.mValue = lineDelta;
		NewFragment();
	}

	/// Ends a sequence at endLabel, or at the end of the section if that is null.
	public void EmitDwarfLineEndEntry(MCSection section, MCSymbol lastLabel, MCSymbol endLabel)
	{
		var label = endLabel;
		if (label == null)
		{
			label = EndSection(section);
			SwitchSection(mContext.ObjectFileInfo.DwarfLineSection);
		}
		EmitDwarfAdvanceLineAddr(int64.MaxValue, lastLabel, label);
	}

	/// Emits a CFI advance from lastLabel to label.
	public void EmitDwarfAdvanceFrameAddr(MCSymbol lastLabel, MCSymbol label)
	{
		let fragment = CurrentFragment;
		fragment.mKind = .DwarfFrame;
		fragment.mExpr = MCBinaryExpr.CreateSub(label, lastLabel, mContext);
		NewFragment();
	}

	public override void Finish()
	{
		base.Finish();
		if (mContext.HadError)
			return;
		FinalizeCGProfile();
		if (!mFrames.IsEmpty)
		{
			if (mHasEHFrame)
				MCDwarfFrameEmitter.Emit(this, mFrames, true);
			if (mHasDebugFrame)
				MCDwarfFrameEmitter.Emit(this, mFrames, false);
		}
		MCDwarfLineTable.Emit(this);
		mContext.mPseudoProbes.Emit(this);
		mAssembler.Finish();
	}
}
