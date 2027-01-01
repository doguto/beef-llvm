// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/MC/MCWinCOFFStreamer.cpp and llvm/lib/Target/X86/MCTargetDesc/X86WinCOFFStreamer.cpp
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;
using BeefLLVM.Support;

namespace BeefLLVM.MC;

/// The number of the section of a symbol: .secnum
class MCCOFFSectionNumberExpr : MCTargetExpr
{
	readonly MCSymbol mSymbol;

	public this(MCSymbol symbol)
	{
		mSymbol = symbol;
	}

	public override void PrintTarget(String strBuffer, MCAsmInfo asmInfo) => asmInfo.PrintName(strBuffer..Append(":secnum:"), mSymbol.mName);
	public override bool EvaluateTarget(out MCValue result, MCAssembler assembler)
	{
		result = .(((WinCOFFObjectWriter)assembler.mWriter).GetSectionNumber(mSymbol.Section));
		return true;
	}
	public override MCFragment FindTargetFragment() => mSymbol.Fragment;
}

/// The offset of a symbol in its section: .secoffset
class MCCOFFSectionOffsetExpr : MCTargetExpr
{
	readonly MCSymbol mSymbol;

	public this(MCSymbol symbol)
	{
		mSymbol = symbol;
	}

	public override void PrintTarget(String strBuffer, MCAsmInfo asmInfo) => asmInfo.PrintName(strBuffer..Append(":secoffset:"), mSymbol.mName);
	public override bool EvaluateTarget(out MCValue result, MCAssembler assembler)
	{
		result = .(assembler.TryGetSymbolOffset(mSymbol, let offset) ? (.)offset : 0);
		return true;
	}
	public override MCFragment FindTargetFragment() => mSymbol.Fragment;
}

/// Assembles a COFF object.
class MCWinCOFFStreamer : MCObjectStreamer
{
	/// Of a target for the C++ environment of Microsoft, for 32-bit x86
	readonly bool mIsMSVC, mIsX86_32;
	/// The one whose definition is not complete.
	MCSymbol mCurrentSymbol;
	/// A COFF.S_ constant of the target for addresses relative to the image
	readonly uint16 mImageRelativeSpecifier;
	WinCOFFObjectWriter Writer => (WinCOFFObjectWriter)mAssembler.mWriter;

	/// Takes ownership of assembler.
	public this(MCAssembler assembler, bool isMSVC, bool isX86_32, uint16 imageRelativeSpecifier) : base(assembler)
	{
		mIsMSVC = isMSVC;
		mIsX86_32 = isX86_32;
		mImageRelativeSpecifier = imageRelativeSpecifier;
	}

	/// The sections that matter come first, in the order of the GNU assembler.
	public override void InitSections()
	{
		let info = mContext.ObjectFileInfo;
		for (let section in MCSection[?](info.TextSection, info.DataSection, info.BSSSection))
		{
			SwitchSection(section);
			EmitCodeAlignment(4);
		}
		SwitchSection(info.TextSection);
	}

	protected override void ChangeSection(MCSection section, uint32 subsection)
	{
		base.ChangeSection(section, subsection);
		// The first symbols of a section are that of the section itself and that of the COMDAT.
		mAssembler.RegisterSymbol(section.mBegin);
		if (section.mGroup != null)
			mAssembler.RegisterSymbol(section.mGroup);
	}

	public override void EmitSymbolAttribute(MCSymbol symbol, MCSymbolAttr attribute)
	{
		mAssembler.RegisterSymbol(symbol);
		switch (attribute)
		{
		case .Weak:
			symbol.mWeakCharacteristics = (.)COFF.IMAGE_WEAK_EXTERN_SEARCH_ALIAS;
			symbol.mIsExternal = true;
		case .WeakAntiDep:
			symbol.mWeakCharacteristics = (.)COFF.IMAGE_WEAK_EXTERN_ANTI_DEPENDENCY;
			symbol.mIsExternal = true;
			symbol.mIsWeakExternal = true;
		case .Global:
			symbol.mIsExternal = true;
		// COFF has nothing like these.
		default:
		}
	}

	public override void EmitELFSize(MCSymbol symbol, MCExpr value) {}
	public override void EmitSymver(MCSymbol symbol, StringView name, bool keepsOriginal) {}
	public override void EmitIdent(StringView text) => Runtime.FatalError("COFF files have no .ident");

	public override void EmitWeakReference(MCSymbol alias, MCSymbol target)
	{
		EmitSymbolAttribute(alias, .Weak);
		alias.mIsWeakExternal = true;
		mAssembler.RegisterSymbol(target);
		alias.SetVariableValue(MCSymbolRefExpr.Create(target, mContext));
	}

	public override void EmitCommonSymbol(MCSymbol symbol, uint64 size, uint64 alignment)
	{
		var size;
		if (mIsMSVC)
		{
			if (alignment > 32)
				Runtime.FatalError("alignment is limited to 32-bytes");
			// The linker derives the alignment from the size.
			size = Math.Max(size, alignment);
		}
		mAssembler.RegisterSymbol(symbol);
		symbol.mIsExternal = true;
		if (!symbol.DeclareCommon(size, alignment))
			Error(scope $"Symbol: {symbol.mName} redeclared as different type");
		if (!mIsMSVC && (alignment > 1))
		{
			PushSection();
			SwitchSection(mContext.ObjectFileInfo.DrectveSection);
			EmitBytes(scope $" -aligncomm:\"{symbol.mName}\",{MathExtras.Log2Ceil(alignment)}");
			PopSection();
		}
	}

	public override void EmitLocalCommonSymbol(MCSymbol symbol, uint64 size, uint64 alignment)
	{
		PushSection();
		SwitchSection(mContext.ObjectFileInfo.BSSSection);
		EmitValueToAlignment(alignment);
		EmitLabel(symbol);
		symbol.mIsExternal = false;
		EmitZeros(size);
		PopSection();
	}

	/// Upstream names no place in the source for these.
	void Error(StringView message) => mContext.ReportError(message, (char8*)null);

	// Definitions of symbols

	public override void BeginCOFFSymbolDef(MCSymbol symbol)
	{
		if (mCurrentSymbol != null)
			Error("starting a new symbol definition without completing the previous one");
		mCurrentSymbol = symbol;
	}

	public override void EmitCOFFSymbolStorageClass(uint32 storageClass)
	{
		if (mCurrentSymbol == null)
			Error("storage class specified outside of symbol definition");
		else if ((storageClass & ~COFF.SSC_Invalid) != 0)
			Error(scope $"storage class value '{(int32)storageClass}' out of range");
		else
		{
			mAssembler.RegisterSymbol(mCurrentSymbol);
			mCurrentSymbol.mCOFFClass = (.)storageClass;
		}
	}

	public override void EmitCOFFSymbolType(uint32 type)
	{
		if (mCurrentSymbol == null)
			Error("symbol type specified outside of a symbol definition");
		else if ((type & ~0xffffU) != 0)
			Error(scope $"type value '{(int32)type}' out of range");
		else
		{
			mAssembler.RegisterSymbol(mCurrentSymbol);
			mCurrentSymbol.mCOFFType = (.)type;
		}
	}

	public override void EndCOFFSymbolDef()
	{
		if (mCurrentSymbol == null)
			Error("ending symbol definition without starting one");
		mCurrentSymbol = null;
	}

	// Data

	void EmitSymbolID(MCSymbol symbol)
	{
		mCurrentSection.EnsureMinAlignment(4);
		let fragment = CurrentFragment;
		fragment.mKind = .SymbolID;
		fragment.mSymbol = symbol;
		NewFragment();
		mAssembler.RegisterSymbol(symbol);
	}

	public override void EmitCOFFSafeSEH(MCSymbol symbol)
	{
		// Platforms with tables of handlers do not need this.
		if (!mIsX86_32 || symbol.mIsSafeSEH)
			return;
		PushSection();
		SwitchSection(mContext.ObjectFileInfo.SXDataSection);
		EmitSymbolID(symbol);
		symbol.mIsSafeSEH = true;
		// The linker requires that handlers are functions.
		symbol.mCOFFType = (.)(COFF.IMAGE_SYM_DTYPE_FUNCTION << COFF.SCT_COMPLEX_TYPE_SHIFT);
		PopSection();
	}

	public override void EmitCOFFSymbolIndex(MCSymbol symbol) => EmitSymbolID(symbol);

	public void EmitFixup(MCExpr value, MCFixupKind kind, int size)
	{
		AddFixup(.(0, value, kind));
		uint8[4] zeros = .();
		EmitBytes(Span<uint8>(&zeros, size));
	}

	MCExpr Reference(MCSymbol symbol, int64 offset, uint16 specifier = 0)
	{
		VisitUsedSymbol(symbol);
		MCExpr result = MCSymbolRefExpr.Create(symbol, mContext, specifier);
		if (offset != 0)
			result = MCBinaryExpr.CreateAdd(result, MCConstantExpr.Create(offset, mContext), mContext);
		return result;
	}

	public override void EmitCOFFSectionIndex(MCSymbol symbol) => EmitFixup(Reference(symbol, 0), FixupKind.FK_SecRel_2, 2);
	public override void EmitCOFFSecRel32(MCSymbol symbol, uint64 offset) => EmitFixup(Reference(symbol, (.)offset), FixupKind.FK_SecRel_4, 4);
	public override void EmitCOFFImgRel32(MCSymbol symbol, int64 offset) =>
		EmitFixup(Reference(symbol, offset, mImageRelativeSpecifier), FixupKind.FK_Data_4, 4);

	public override void EmitCOFFSecNumber(MCSymbol symbol)
	{
		VisitUsedSymbol(symbol);
		EmitFixup(new:(mContext.mAlloc) MCCOFFSectionNumberExpr(symbol), FixupKind.FK_Data_4, 4);
	}

	public override void EmitCOFFSecOffset(MCSymbol symbol)
	{
		VisitUsedSymbol(symbol);
		EmitFixup(new:(mContext.mAlloc) MCCOFFSectionOffsetExpr(symbol), FixupKind.FK_Data_4, 4);
	}

	public override void EmitCGProfileEntry(MCSymbol from, MCSymbol to, uint64 count)
	{
		if (!from.mIsTemporary && !to.mIsTemporary)
			Writer.mCGProfile.Add((from, to, count));
	}

	// Unwind information

	public override void EmitWinEHHandlerData(char8* location)
	{
		base.EmitWinEHHandlerData(location);
		// The directive switches to .xdata, which continues with the data.
		if (mCurrentWinFrame != null)
			MCWin64EH.EmitUnwindInfo(this, mCurrentWinFrame, mImageRelativeSpecifier);
	}

	protected override void EmitWindowsUnwindTables(WinFrameInfo frame) => MCWin64EH.EmitUnwindInfo(this, frame, mImageRelativeSpecifier);

	protected override void FinishObject()
	{
		EmitFrames();
		if (!mWinFrames.IsEmpty)
			MCWin64EH.Emit(this, mWinFrames, mImageRelativeSpecifier);

		// The writer fills these.
		if (Writer.mEmitsAddrsig)
			SwitchSection(mContext.GetCOFFSection(".llvm_addrsig", COFF.IMAGE_SCN_LNK_REMOVE));
		if (!Writer.mCGProfile.IsEmpty)
		{
			for (let (from, to, count) in Writer.mCGProfile)
			{
				if (mAssembler.RegisterSymbol(from))
					from.mIsExternal = true;
				if (mAssembler.RegisterSymbol(to))
					to.mIsExternal = true;
			}
			SwitchSection(mContext.GetCOFFSection(".llvm.call-graph-profile", COFF.IMAGE_SCN_LNK_REMOVE));
		}
		FinishTables();
	}
}
