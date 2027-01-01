// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/MC/MCAssembler.cpp
using System;
using System.Collections;
using BeefLLVM.Support;

namespace BeefLLVM.MC;

/// Lays out the fragments an MCObjectStreamer collected and evaluates their fixups.
class MCAssembler
{
	public MCContext mContext;
	public MCAsmBackend mBackend ~ delete _;
	public MCCodeEmitter mEmitter ~ delete _;
	public MCObjectWriter mWriter ~ delete _;
	public List<MCSection> mSections = new .() ~ delete _;
	public List<MCSymbol> mSymbols = new .() ~ delete _;
	/// Every instruction gets its longest form at once.
	public bool mRelaxesAll;
	/// Fragments have offsets.
	public bool HasLayout { get; private set; }
	/// The offsets do not change any more.
	public bool HasFinalLayout { get; private set; }
	/// Errors of the current relaxation step, which the next one may resolve.
	List<(String message, char8* location)> mPendingErrors = new .() ~ {
		ClearPendingErrors();
		delete _;
	};

	/// Takes ownership of all but context.
	public this(MCContext context, MCAsmBackend backend, MCCodeEmitter emitter, MCObjectWriter writer)
	{
		mContext = context;
		mBackend = backend;
		mEmitter = emitter;
		mWriter = writer;
		writer.mAsm = this;
	}

	/// Returns whether section is new.
	public bool RegisterSection(MCSection section)
	{
		if (section.mIsRegistered)
			return false;
		section.mIsRegistered = true;
		mSections.Add(section);
		return true;
	}

	/// Returns whether symbol is new.
	public bool RegisterSymbol(MCSymbol symbol)
	{
		if (symbol.mIsRegistered)
			return false;
		symbol.mIsRegistered = true;
		mSymbols.Add(symbol);
		return true;
	}

	/// Relocations that the source asks for, and where they are.
	public List<(MCExpr offset, MCFixup fixup)> mRelocDirectives = new .() ~ delete _;

	void AddRelocDirectives()
	{
		for (let (offset, fixup) in mRelocDirectives)
		{
			if (!offset.EvaluateAsValue(let value, this))
			{
				mContext.ReportError(".reloc offset is not relocatable", offset.mLocation);
				continue;
			}
			let fragment = (value.mAddSym != null) ? value.mAddSym.mFragment : null;
			if ((value.mSubSym != null) || (fragment == null))
			{
				mContext.ReportError(".reloc offset is not relative to a section", offset.mLocation);
				continue;
			}
			var added = fixup;
			added.mOffset = (.)((int64)value.mAddSym.mOffset + value.mConstant);
			fragment.mParent.InsertFixup(fragment, added);
		}
	}

	void RecordError(StringView message, MCExpr expr, char8* location = null)
	{
		let error = new String(message)..Append(": ");
		expr.Print(error, mContext.mAsmInfo);
		mPendingErrors.Add((error, (location != null) ? location : expr.mLocation));
	}

	void FlushPendingErrors()
	{
		for (let (message, location) in mPendingErrors)
			mContext.ReportError(message, location);
		ClearPendingErrors();
	}

	void ClearPendingErrors()
	{
		for (let error in mPendingErrors)
			delete error.message;
		mPendingErrors.Clear();
	}

	/// The offset of a symbol in its section, or false if it is undefined.
	public bool TryGetSymbolOffset(MCSymbol symbol, out uint64 offset)
	{
		offset = 0;
		if (!symbol.IsVariable)
		{
			if (symbol.mFragment == null)
				return false;
			offset = symbol.mFragment.mOffset + symbol.mOffset;
			return true;
		}
		if (!symbol.mValue.EvaluateAsValue(let target, this))
			Runtime.FatalError(scope $"cannot evaluate equated symbol '{symbol.mName}'");
		offset = (uint64)target.mConstant;
		if (target.mAddSym != null)
		{
			if (!TryGetSymbolOffset(target.mAddSym, let add))
				return false;
			offset &+= add;
		}
		if (target.mSubSym != null)
		{
			if (!TryGetSymbolOffset(target.mSubSym, let sub))
				return false;
			offset &-= sub;
		}
		return true;
	}

	public uint64 GetSymbolOffset(MCSymbol symbol)
	{
		if (!TryGetSymbolOffset(symbol, let offset))
			Runtime.FatalError(scope $"cannot evaluate undefined symbol '{symbol.mName}'");
		return offset;
	}

	/// The symbol that symbol is defined relative to, or null if it is absolute.
	public MCSymbol GetBaseSymbol(MCSymbol symbol)
	{
		if (!symbol.IsVariable)
			return symbol;
		if (!symbol.mValue.EvaluateAsValue(let value, this))
		{
			mContext.ReportError(scope $"expression could not be evaluated (the value of symbol '{symbol.mName}')", symbol.mValue.mLocation);
			return null;
		}
		if (value.mSubSym != null)
		{
			mContext.ReportError(scope $"symbol '{value.mSubSym.mName}' could not be evaluated in a subtraction expression", symbol.mValue.mLocation);
			return null;
		}
		if ((value.mAddSym != null) && value.mAddSym.IsCommon)
		{
			mContext.ReportError(scope $"Common symbol '{value.mAddSym.mName}' cannot be used in assignment expr", symbol.mValue.mLocation);
			return null;
		}
		return value.mAddSym;
	}

	public uint64 GetSectionAddressSize(MCSection section) => section.mLast.mOffset + (.)section.mLast.mFixedSize;

	/// Returns whether value is final. target is what remains for a relocation otherwise.
	bool EvaluateFixup(MCFragment fragment, ref MCFixup fixup, out MCValue target, out uint64 value)
	{
		value = 0;
		if (!fixup.mValue.EvaluateAsRelocatable(out target, this))
		{
			mContext.ReportError("expected relocatable expression", fixup.mValue);
			return true;
		}
		mBackend.EvaluateFixup(ref fixup, ref target);
		let add = target.mAddSym;
		let sub = target.mSubSym;
		value = (uint64)target.mConstant;
		if ((add != null) && add.IsDefined)
			value &+= GetSymbolOffset(add);
		if ((sub != null) && sub.IsDefined)
			value &-= GetSymbolOffset(sub);
		if (!fixup.mPCRel)
			return target.IsAbsolute;
		value &-= fragment.mOffset + (.)fixup.mOffset;
		return (add != null) && (sub == null) && add.IsDefined && !add.IsAbsolute && mWriter.IsPCRelFullyResolved(add, fragment);
	}

	uint64 ComputeFragmentSize(MCFragment fragment)
	{
		switch (fragment.mKind)
		{
		case .SymbolID:
			return (.)fragment.mFixedSize + 4;
		case .Data, .Relaxable, .LEB, .DwarfFrame, .DwarfLine:
			return (.)(fragment.mFixedSize + fragment.mTailSize);
		case .CodeViewLines, .CodeViewRange, .CodeViewStrings:
			return (.)(fragment.mFixedSize + fragment.Tail.Length);
		case .Align, .BoundaryAlign, .Nops:
			return (.)fragment.mFixedSize + fragment.mPadding;
		case .Fill:
			if (!fragment.mExpr.EvaluateKnownAbsolute(let count, this))
			{
				RecordError("expected assembly-time absolute expression", fragment.mExpr, fragment.mLocation);
				return (.)fragment.mFixedSize;
			}
			if (count < 0)
			{
				RecordError("invalid number of bytes", fragment.mExpr, fragment.mLocation);
				return (.)fragment.mFixedSize;
			}
			return (.)(fragment.mFixedSize + count * fragment.mValueSize);
		case .Org:
			if (!fragment.mExpr.EvaluateAsValue(let value, this))
			{
				RecordError("expected assembly-time absolute expression", fragment.mExpr);
				return (.)fragment.mFixedSize;
			}
			let start = (int64)fragment.mOffset + fragment.mFixedSize;
			var target = value.mConstant;
			if (value.mAddSym != null)
			{
				if (!TryGetSymbolOffset(value.mAddSym, let offset))
				{
					RecordError("expected absolute expression", fragment.mExpr);
					return (.)fragment.mFixedSize;
				}
				target += (.)offset;
			}
			if ((target < start) || (target - start >= 0x40000000))
			{
				RecordError(scope $"invalid .org offset '{target}' (at offset '{start}')", fragment.mExpr);
				return (.)fragment.mFixedSize;
			}
			return (.)(target - (int64)fragment.mOffset);
		}
	}

	void LayoutSection(MCSection section)
	{
		uint64 offset = 0;
		for (var fragment = section.mFirst; fragment != null; fragment = fragment.mNext)
		{
			fragment.mOffset = offset;
			if (fragment.mKind == .Align)
			{
				offset += (.)fragment.mFixedSize;
				let aligned = MathExtras.AlignTo(offset, fragment.mAlignment);
				fragment.mPadding = (aligned - offset > fragment.mMaxBytesToEmit) ? 0 : (aligned - offset);
				offset += fragment.mPadding;
			}
			else
				offset += ComputeFragmentSize(fragment);
		}
	}

	void RelaxInstruction(MCFragment fragment)
	{
		if (!mBackend.MayNeedRelaxation(fragment.mInst))
			return;
		var needsRelaxation = false;
		for (var fixup in ref fragment.TailFixups)
		{
			let isResolved = EvaluateFixup(fragment, ref fixup, let target, let value);
			if (mBackend.FixupNeedsRelaxation(fixup, target, value, isResolved))
			{
				needsRelaxation = true;
				break;
			}
		}
		if (!needsRelaxation)
			return;
		mBackend.RelaxInstruction(fragment.mInst);
		let bytes = scope List<uint8>();
		let fixups = scope List<MCFixup>();
		mEmitter.EncodeInstruction(fragment.mInst, bytes, fixups);
		fragment.SetTail(bytes, fixups);
	}

	void RelaxBoundaryAlign(MCFragment fragment)
	{
		if (fragment.mLastAligned == null)
			return;
		let start = fragment.mOffset + (.)fragment.mFixedSize;
		uint64 size = 0;
		for (var aligned = fragment.mNext; true; aligned = aligned.mNext)
		{
			size += ComputeFragmentSize(aligned);
			if (aligned == fragment.mLastAligned)
				break;
		}
		let end = start + size;
		let boundary = fragment.mAlignment;
		let needsPadding = (start / boundary != (end - 1) / boundary) || (end % boundary == 0);
		fragment.mPadding = needsPadding ? (MathExtras.AlignTo(start, boundary) - start) : 0;
	}

	void RelaxLEB(MCFragment fragment)
	{
		if (!fragment.mExpr.EvaluateAsAbsolute(let value, this))
		{
			mContext.ReportError(scope $".{fragment.mIsSigned ? "s" : "u"}leb128 expression is not absolute", fragment.mExpr);
			fragment.mExpr = MCConstantExpr.Create(0, mContext);
		}
		// Never shrink, or relaxation might not end.
		let bytes = scope List<uint8>();
		if (fragment.mIsSigned)
			LEB128.EncodeSLEB128(value, bytes, fragment.mTailSize);
		else
			LEB128.EncodeULEB128((.)value, bytes, fragment.mTailSize);
		fragment.SetTail(bytes);
	}

	void RelaxDwarfFrame(MCFragment fragment)
	{
		if (!fragment.mExpr.EvaluateAsAbsolute(let delta, this))
		{
			mContext.ReportError("invalid CFI advance_loc expression", fragment.mExpr);
			fragment.mExpr = MCConstantExpr.Create(0, mContext);
			return;
		}
		let bytes = scope List<uint8>();
		MCDwarfFrameEmitter.EncodeAdvanceLoc((.)delta, bytes);
		fragment.SetTail(bytes);
	}

	void RelaxDwarfLine(MCFragment fragment)
	{
		if (!fragment.mExpr.EvaluateKnownAbsolute(let delta, this))
			Runtime.FatalError("the distance between two rows of a line table is not known");
		let bytes = scope List<uint8>();
		MCDwarfLineAddr.Encode(mContext, fragment.mValue, (.)delta, bytes);
		fragment.SetTail(bytes);
	}

	/// Returns whether the size changed.
	bool RelaxFragment(MCFragment fragment)
	{
		let size = ComputeFragmentSize(fragment);
		switch (fragment.mKind)
		{
		case .Relaxable: RelaxInstruction(fragment);
		case .BoundaryAlign: RelaxBoundaryAlign(fragment);
		case .LEB: RelaxLEB(fragment);
		case .DwarfFrame: RelaxDwarfFrame(fragment);
		case .DwarfLine: RelaxDwarfLine(fragment);
		case .Fill, .Org: return fragment.mNext.mOffset - fragment.mOffset != size;
		case .CodeViewLines: mContext.CodeView.EncodeInlineLineTable(this, fragment.mCodeView);
		case .CodeViewRange: mContext.CodeView.EncodeDefRange(this, fragment);
		case .Data, .Align, .Nops, .SymbolID, .CodeViewStrings: return false;
		}
		return ComputeFragmentSize(fragment) != size;
	}

	/// Relaxes the sections before firstStable. Returns the index after which no section can change, 0 if all are done.
	int RelaxOnce(int firstStable)
	{
		ClearPendingErrors();
		int result = 0;
		var end = firstStable;
		for (int i = 0; i != end; i++)
		{
			let section = mSections[i];
			var maxIterations = section.mLast.mLayoutOrder + 1;
			while (true)
			{
				var changed = false;
				for (var fragment = section.mFirst; fragment != null; fragment = fragment.mNext)
				{
					if ((fragment.mKind != .Data) && RelaxFragment(fragment))
						changed = true;
				}
				if (!changed)
					break;
				// Something in another section may depend on this one.
				end = mSections.Count;
				result = i;
				if (--maxIterations == 0)
					break;
				LayoutSection(section);
			}
		}
		return result;
	}

	void Layout()
	{
		for (let section in mSections)
			section.JoinSubsections();
		HasLayout = true;
		for (let section in mSections)
			LayoutSection(section);
		var firstStable = mSections.Count;
		while (true)
		{
			firstStable = RelaxOnce(firstStable);
			if (firstStable <= 0)
				break;
			if (mContext.HadError)
				return;
		}
		if (mBackend.FinishLayout(this))
		{
			for (let section in mSections)
				LayoutSection(section);
		}
		FlushPendingErrors();
		mWriter.ExecutePostLayoutBinding();
		HasFinalLayout = true;
		AddRelocDirectives();

		for (let section in mSections)
		{
			for (var fragment = section.mFirst; fragment != null; fragment = fragment.mNext)
			{
				for (var fixup in ref fragment.Fixups)
				{
					let isResolved = EvaluateFixup(fragment, ref fixup, let target, let value);
					// Relocations that the source asks for are always there.
					mBackend.ApplyFixup(this, fragment, fixup, target, fragment.Contents.Ptr + fixup.mOffset, value, isResolved && !FixupKind.IsRelocation(fixup.mKind));
				}
				for (var fixup in ref fragment.TailFixups)
				{
					let isResolved = EvaluateFixup(fragment, ref fixup, let target, let value);
					mBackend.ApplyFixup(this, fragment, fixup, target, fragment.Tail.Ptr + (fixup.mOffset - fragment.mFixedSize), value, isResolved);
				}
			}
		}
	}

	void WriteFragment(List<uint8> output, MCFragment fragment)
	{
		output.AddRange(fragment.Contents);
		switch (fragment.mKind)
		{
		case .Data:
		case .Relaxable, .LEB, .DwarfFrame, .DwarfLine, .CodeViewLines, .CodeViewRange, .CodeViewStrings:
			output.AddRange(fragment.Tail);
		case .SymbolID:
			var index = fragment.mSymbol.mIndex;
			output.AddRange(Span<uint8>((.)&index, 4));
		case .Align:
			if (fragment.mEmitNops)
			{
				if (fragment.mPadding != 0)
					mBackend.WriteNopData(output, fragment.mPadding, fragment.mMaxNopSize, fragment.mMode);
				break;
			}
			if (fragment.mPadding % fragment.mValueSize != 0)
				Runtime.FatalError(scope $"alignment padding of {fragment.mPadding} bytes is not a multiple of the fill value's size");
			WriteRepeated(output, fragment, fragment.mPadding);
		case .Nops:
			// The size came from the source.
			let maxNopSize = mBackend.GetMaxNopSize(fragment.mMode);
			if (fragment.mMaxNopSize > maxNopSize)
			{
				mContext.mErrorLocation = fragment.mLocation;
				mContext.ReportError(scope $"illegal NOP size {fragment.mMaxNopSize}. (expected within [0, {maxNopSize}])");
				mContext.mErrorLocation = null;
				break;
			}
			mBackend.WriteNopData(output, fragment.mPadding, fragment.mMaxNopSize, fragment.mMode);
		case .BoundaryAlign:
			if (fragment.mPadding != 0)
				mBackend.WriteNopData(output, fragment.mPadding, fragment.mMaxNopSize, fragment.mMode);
		case .Fill, .Org:
			WriteRepeated(output, fragment, ComputeFragmentSize(fragment) - (.)fragment.mFixedSize);
		}
	}

	static void WriteRepeated(List<uint8> output, MCFragment fragment, uint64 size)
	{
		let ptr = output.GrowUninitialized((.)size);
		if (fragment.mValue == 0)
		{
			Internal.MemSet(ptr, 0, (.)size);
			return;
		}
		for (int i < (int)size)
			ptr[i] = (uint8)(fragment.mValue >> ((i % fragment.mValueSize) * 8));
	}

	/// Appends the contents of section, which are none for one without file contents.
	public void WriteSectionData(List<uint8> output, MCSection section)
	{
		if (!section.IsBss)
		{
			for (var fragment = section.mFirst; fragment != null; fragment = fragment.mNext)
				WriteFragment(output, fragment);
			FlushPendingErrors();
			return;
		}
		for (var fragment = section.mFirst; fragment != null; fragment = fragment.mNext)
		{
			var hasNonZero = ((fragment.mKind == .Fill) || (fragment.mKind == .Org) || (fragment.mKind == .Align)) && (fragment.mValue != 0);
			for (let byte in fragment.Contents)
				hasNonZero |= byte != 0;
			for (let byte in fragment.Tail)
				hasNonZero |= byte != 0;
			if (hasNonZero)
				mContext.ReportError(scope $"BSS section '{section.mName}' cannot have non-zero bytes");
			else if (!fragment.Fixups.IsEmpty || !fragment.TailFixups.IsEmpty)
				mContext.ReportError(scope $"BSS section '{section.mName}' cannot have fixups");
			else
				continue;
			break;
		}
	}

	/// Lays everything out and writes the object.
	public void Finish()
	{
		Layout();
		if (!mContext.HadError)
			mWriter.WriteObject();
	}
}
