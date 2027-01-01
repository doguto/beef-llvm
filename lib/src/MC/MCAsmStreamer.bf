// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/MC/{MCAsmStreamer,MCAsmInfoELF}.cpp
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;
using BeefLLVM.Support;

namespace BeefLLVM.MC;

/// Writes assembly text for the GNU assembler.
class MCAsmStreamer : MCStreamer
{
	String mOutput;
	MCInstPrinter mInstPrinter ~ delete _;
	MCAsmInfo mAsmInfo;
	bool mEmittedSectionDirective;

	/// What the end of the next line says as a comment. Every comment ends with a line feed.
	String mComments = new .() ~ delete _;
	readonly bool mIsVerbose;
	/// For comments with the bytes of instructions, or null.
	MCCodeEmitter mEmitter ~ delete _;
	MCAsmBackend mBackend ~ delete _;

	const int cCommentColumn = 40;

	/// Appends to output. Takes ownership of instPrinter. isVerbose adds comments that explain the output.
	public this(MCContext context, MCInstPrinter instPrinter, String output, bool isVerbose = false) : base(context)
	{
		mIsVerbose = isVerbose;
		mOutput = output;
		mInstPrinter = instPrinter;
		mAsmInfo = context.mAsmInfo;
		context.mUsesNamesOnTempLabels = true;
		if (isVerbose)
			instPrinter.mComments = mComments;
	}

	public override bool IsVerboseAsm => mIsVerbose;
	public override bool HasRawTextSupport => true;
	public override bool ShowsEncoding => mEmitter != null;

	/// Adds the bytes to instructions, if the output has comments at all. Takes ownership of emitter and backend.
	public void ShowEncoding(MCCodeEmitter emitter, MCAsmBackend backend)
	{
		mEmitter = emitter;
		mBackend = backend;
	}

	public override void AddComment(StringView text, bool endsLine = true)
	{
		if (!mIsVerbose)
			return;
		mComments.Append(text);
		if (endsLine)
			mComments.Append('\n');
	}

	public override void EmitMode(uint8 mode, StringView directive)
	{
		base.EmitMode(mode, directive);
		mOutput.Append('\t');
		mOutput.Append(directive);
		mOutput.Append('\n');
	}

	public override void EmitSyntaxDirective()
	{
		if (mAsmInfo.mAssemblerDialect != 1)
			return;
		mOutput.Append("\t.intel_syntax noprefix");
		EmitEOL();
	}

	public override void AddBlankLine() => EmitEOL();

	public override void EmitRawComment(StringView text, bool hasTab = true)
	{
		if (hasTab)
			mOutput.Append('\t');
		mOutput.Append("#", text);
		EmitEOL();
	}

	public override void EmitRawText(StringView text)
	{
		mOutput.Append(text.EndsWith('\n') ? text.Substring(0, text.Length - 1) : text);
		EmitEOL();
	}

	/// The column behind the first mScanned bytes of the output.
	int mColumn;
	int mScanned;

	/// How many columns the current line takes so far. (formatted_raw_ostream)
	int Column
	{
		get
		{
			while (mScanned < mOutput.Length)
			{
				let c = (uint8)mOutput[mScanned];
				let length = (c < 0xC0) ? 1 : (c < 0xE0) ? 2 : (c < 0xF0) ? 3 : (c < 0xF8) ? 4 : (c < 0xFC) ? 5 : 6;
				if (mScanned + length > mOutput.Length)
					break;
				if (length > 1)
				{
					// Characters of more than one byte take one column. Upstream goes back two for bytes that are none, even if they include the end of the line.
					bool isValid = length <= 4;
					for (int i = 1; i < length; i++)
						isValid &= ((uint8)mOutput[mScanned + i] & 0xC0) == 0x80;
					mColumn += isValid ? 1 : -2;
				}
				else if (c == (.)'\n' || c == (.)'\r')
					mColumn = 0;
				else if (c == (.)'\t')
					// Upstream does not count a tab at a tab stop, and those at the start of the line are at one.
					mColumn = (mColumn + 7) & ~7;
				else if ((c >= 0x20) && (c < 0x7F))
					mColumn++;
				mScanned += length;
			}
			return mColumn;
		}
	}

	String mExplicitComments = new .() ~ delete _;

	public override void AddExplicitComment(StringView text)
	{
		if (text == ";")
			return;
		if (text.StartsWith("//"))
			mExplicitComments.Append("\t#", text.Substring(2));
		else if (text.StartsWith("/*"))
		{
			int position = 2, length = text.Length - 2;
			// emit each line in comment as separate newline.
			repeat
			{
				var next = position;
				while ((next < length) && (text[next] != '\r') && (text[next] != '\n'))
					next++;
				mExplicitComments.Append("\t#", text.Substring(position, next - position));
				// If we have another line in this comment add line
				if (next < length)
					mExplicitComments.Append('\n');
				position = next + 1;
			}
			while (position < length);
		}
		else
			mExplicitComments.Append("\t", text);
		// full line comments immediately output
		if (text.EndsWith('\n'))
			EmitExplicitComments();
	}

	void EmitExplicitComments()
	{
		mOutput.Append(mExplicitComments);
		mExplicitComments.Clear();
	}

	/// Ends the line, after the comments for it.
	void EmitEOL()
	{
		EmitExplicitComments();
		if (mComments.IsEmpty)
		{
			mOutput.Append('\n');
			return;
		}
		for (let line in mComments.Substring(0, mComments.Length - 1).Split('\n'))
		{
			mOutput.Append(' ', Math.Max(cCommentColumn - Column, 1));
			mOutput.Append("# ", line, "\n");
		}
		mComments.Clear();
	}

	void PrintSymbol(MCSymbol symbol) => mAsmInfo.PrintName(mOutput, symbol.mName);

	/// An assembler starts in .text, too, so that needs no directive.
	public override void InitSections() => mCurrentSection = mContext.ObjectFileInfo.TextSection;

	public override void SwitchSection(MCSection section, uint32 subsection = 0)
	{
		if (!mEmittedSectionDirective || (section != mCurrentSection) || (subsection != mCurrentSubsection))
		{
			mEmittedSectionDirective = true;
			PrintSwitchToSection(section, subsection);
		}
		base.SwitchSection(section, subsection);
	}

	public override void EmitConditionalAssignment(MCSymbol symbol, MCSymbolRefExpr target)
	{
		mOutput.Append(".lto_set_conditional ");
		PrintSymbol(symbol);
		mOutput.Append(", ");
		target.Print(mOutput, mContext.mAsmInfo);
		EmitEOL();
	}

	public override void EmitRelocDirective(MCExpr offset, StringView name, MCExpr expr, char8* location)
	{
		mOutput.Append("\t.reloc ");
		offset.Print(mOutput, mContext.mAsmInfo);
		mOutput.AppendF(", {}", name);
		if (expr != null)
		{
			mOutput.Append(", ");
			expr.Print(mOutput, mContext.mAsmInfo);
		}
		EmitEOL();
	}

	public override bool PopSection()
	{
		let (hasSection, section, subsection) = PopSectionStack();
		if (!hasSection)
			return false;
		// Says where it is even if that is no change.
		if (section != null)
			PrintSwitchToSection(section, subsection);
		return true;
	}

	void PrintSwitchToSection(MCSection section, uint32 subsection)
	{
		if (section.mIsCOFF)
		{
			PrintCOFFSection(section);
			return;
		}
		if (!section.IsUnique && ((section.mName == ".text") || (section.mName == ".data") || (section.mName == ".bss")))
		{
			mOutput.AppendF("\t{}", section.mName);
			if (subsection != 0)
				mOutput.AppendF("\t{}", subsection);
			mOutput.Append('\n');
			return;
		}
		PrintSectionDirective(section);
		if (subsection != 0)
			mOutput.AppendF("\t.subsection\t{}\n", subsection);
	}

	void PrintSectionDirective(MCSection section)
	{
		mOutput.Append("\t.section\t");
		PrintSectionName(section.mName);
		mOutput.Append(",\"");
		(uint32, char8)[?] flags = .((ELF.SHF_ALLOC, 'a'), (ELF.SHF_EXCLUDE, 'e'), (ELF.SHF_EXECINSTR, 'x'), (ELF.SHF_WRITE, 'w'),
			(ELF.SHF_MERGE, 'M'), (ELF.SHF_STRINGS, 'S'), (ELF.SHF_TLS, 'T'), (ELF.SHF_LINK_ORDER, 'o'), (ELF.SHF_GROUP, 'G'),
			(mContext.IsSolaris ? ELF.SHF_SUNW_NODISCARD : ELF.SHF_GNU_RETAIN, 'R'), (ELF.SHF_X86_64_LARGE, 'l'));
		var rest = section.mFlags;
		for (let (flag, letter) in flags)
		{
			if ((section.mFlags & flag) != 0)
				mOutput.Append(letter);
			rest &= ~flag;
		}
		if (rest != 0)
			Runtime.FatalError(scope $"section {section.mName} has unsupported flags {rest}");
		mOutput.Append("\",@");
		switch (section.mType)
		{
		case ELF.SHT_INIT_ARRAY: mOutput.Append("init_array");
		case ELF.SHT_FINI_ARRAY: mOutput.Append("fini_array");
		case ELF.SHT_PREINIT_ARRAY: mOutput.Append("preinit_array");
		case ELF.SHT_NOBITS: mOutput.Append("nobits");
		case ELF.SHT_NOTE: mOutput.Append("note");
		case ELF.SHT_PROGBITS: mOutput.Append("progbits");
		case ELF.SHT_X86_64_UNWIND: mOutput.Append("unwind");
		case ELF.SHT_LLVM_ODRTAB: mOutput.Append("llvm_odrtab");
		case ELF.SHT_LLVM_LINKER_OPTIONS: mOutput.Append("llvm_linker_options");
		case ELF.SHT_LLVM_CALL_GRAPH_PROFILE: mOutput.Append("llvm_call_graph_profile");
		case ELF.SHT_LLVM_DEPENDENT_LIBRARIES: mOutput.Append("llvm_dependent_libraries");
		case ELF.SHT_LLVM_SYMPART: mOutput.Append("llvm_sympart");
		case ELF.SHT_LLVM_BB_ADDR_MAP: mOutput.Append("llvm_bb_addr_map");
		case ELF.SHT_LLVM_OFFLOADING: mOutput.Append("llvm_offloading");
		case ELF.SHT_LLVM_LTO: mOutput.Append("llvm_lto");
		case ELF.SHT_LLVM_JT_SIZES: mOutput.Append("llvm_jt_sizes");
		case ELF.SHT_LLVM_CFI_JUMP_TABLE: mOutput.Append("llvm_cfi_jump_table");
		case ELF.SHT_LLVM_CALL_GRAPH: mOutput.Append("llvm_call_graph");
		default: mOutput.AppendF("0x{:x}", section.mType);
		}
		if (section.mEntrySize != 0)
		{
			if (((section.mFlags & ELF.SHF_MERGE) == 0) && (section.mType != ELF.SHT_LLVM_CFI_JUMP_TABLE))
				Runtime.FatalError(scope $"section {section.mName} has an entry size but cannot be merged");
			mOutput.AppendF(",{}", section.mEntrySize);
		}
		if ((section.mFlags & ELF.SHF_LINK_ORDER) != 0)
		{
			mOutput.Append(',');
			if (section.mLinkedToSym != null)
				PrintSectionName(section.mLinkedToSym.mName);
			else
				mOutput.Append('0');
		}
		if ((section.mFlags & ELF.SHF_GROUP) != 0)
		{
			mOutput.Append(',');
			PrintSectionName(section.mGroup.mName);
			if (section.mIsComdat)
				mOutput.Append(",comdat");
		}
		if (section.IsUnique)
			mOutput.AppendF(",unique,{}", section.mUniqueID);
		mOutput.Append('\n');
	}

	/// Section names have their own quoting rules.
	void PrintSectionName(StringView name)
	{
		var needsQuotes = false;
		for (let c in name.RawChars)
			needsQuotes |= !(((c >= '0') && (c <= '9')) || ((c >= 'a') && (c <= 'z')) || ((c >= 'A') && (c <= 'Z')) || (c == '_') || (c == '.'));
		if (!needsQuotes)
		{
			mOutput.Append(name);
			return;
		}
		mOutput.Append('"');
		for (int i < name.Length)
		{
			let c = name[i];
			if (c == '"')
				mOutput.Append("\\\"");
			else if (c != '\\')
				mOutput.Append(c);
			else if (i + 1 == name.Length)
				mOutput.Append(@"\\");
			else
				// Keeps escapes that are in the name.
				mOutput.Append(name.Substring(i++, 2));
		}
		mOutput.Append('"');
	}

	public override void EmitLabel(MCSymbol symbol)
	{
		base.EmitLabel(symbol);
		PrintSymbol(symbol);
		mOutput.Append(":");
		EmitEOL();
	}

	void PrintLine(StringView directive, MCSymbol symbol, MCExpr value)
	{
		mOutput.Append(directive);
		PrintSymbol(symbol);
		mOutput.Append(", ");
		value.Print(mOutput, mAsmInfo);
		EmitEOL();
	}

	public override void EmitAssignment(MCSymbol symbol, MCExpr value)
	{
		PrintSymbol(symbol);
		mOutput.Append(" = ");
		value.Print(mOutput, mAsmInfo);
		EmitEOL();
		base.EmitAssignment(symbol, value);
	}

	public override void EmitSymbolAttribute(MCSymbol symbol, MCSymbolAttr attribute)
	{
		// COFF files have no types and visibilities like these.
		if (mContext.IsCOFF && (attribute != .Global) && (attribute != .Weak) && (attribute != .WeakAntiDep))
			return;
		StringView directive;
		StringView type = default;
		switch (attribute)
		{
		case .Global: directive = "\t.globl\t";
		case .Weak: directive = "\t.weak\t";
		case .WeakAntiDep: directive = "\t.weak_anti_dep\t";
		case .Local: directive = "\t.local\t";
		case .Hidden: directive = "\t.hidden\t";
		case .Internal: directive = "\t.internal\t";
		case .Protected: directive = "\t.protected\t";
		case .TypeFunction: directive = "\t.type\t"; type = ",@function";
		case .TypeIndFunction: directive = "\t.type\t"; type = ",@gnu_indirect_function";
		case .TypeObject: directive = "\t.type\t"; type = ",@object";
		case .TypeTLS: directive = "\t.type\t"; type = ",@tls_object";
		case .TypeCommon: directive = "\t.type\t"; type = ",@common";
		case .TypeNoType: directive = "\t.type\t"; type = ",@notype";
		case .TypeGnuUniqueObject: directive = "\t.type\t"; type = ",@gnu_unique_object";
		}
		mOutput.Append(directive);
		PrintSymbol(symbol);
		mOutput.Append(type, "");
		EmitEOL();
	}

	public override void EmitELFSize(MCSymbol symbol, MCExpr value)
	{
		if (!mContext.IsCOFF)
			PrintLine("\t.size\t", symbol, value);
	}

	public override void EmitCommonSymbol(MCSymbol symbol, uint64 size, uint64 alignment)
	{
		mOutput.Append("\t.comm\t");
		PrintSymbol(symbol);
		mOutput.AppendF(",{},{}", size, mContext.IsCOFF ? (uint64)Log2(alignment) : alignment);
		EmitEOL();
	}

	public override void EmitLocalCommonSymbol(MCSymbol symbol, uint64 size, uint64 alignment)
	{
		if (!mContext.IsCOFF)
		{
			base.EmitLocalCommonSymbol(symbol, size, alignment);
			return;
		}
		mOutput.Append("\t.lcomm\t");
		PrintSymbol(symbol);
		mOutput.AppendF(",{}", size);
		if (alignment > 1)
			mOutput.AppendF(",{}", alignment);
		EmitEOL();
	}

	public override void EmitSymver(MCSymbol symbol, StringView name, bool keepsOriginal)
	{
		mOutput.Append(".symver ");
		PrintSymbol(symbol);
		mOutput.Append(", ", name);
		if (!keepsOriginal && !name.Contains("@@@"))
			mOutput.Append(", remove");
		EmitEOL();
	}

	public override void EmitWeakReference(MCSymbol alias, MCSymbol target)
	{
		mOutput.Append(".weakref ");
		PrintSymbol(alias);
		mOutput.Append(", ");
		PrintSymbol(target);
		EmitEOL();
	}

	void PrintQuotedString(Span<uint8> data)
	{
		mOutput.Append('"');
		for (let byte in data)
		{
			let c = (char8)byte;
			switch (c)
			{
			case '"', '\\': mOutput..Append('\\').Append(c);
			case '\b': mOutput.Append("\\b");
			case '\f': mOutput.Append("\\f");
			case '\n': mOutput.Append("\\n");
			case '\r': mOutput.Append("\\r");
			case '\t': mOutput.Append("\\t");
			default:
				if ((byte >= 32) && (byte < 127))
					mOutput.Append(c);
				else
					mOutput..Append('\\')..Append((char8)('0' + (byte >> 6)))..Append((char8)('0' + ((byte >> 3) & 7))).Append((char8)('0' + (byte & 7)));
			}
		}
		mOutput.Append('"');
	}

	public override void EmitBinaryData(Span<uint8> data)
	{
		const int cColumns = 4;
		for (int i = 0; i < data.Length; i += cColumns)
		{
			mOutput.Append("\t.byte\t");
			for (int j = i; j < Math.Min(i + cColumns, data.Length); j++)
				mOutput.AppendF((j > i) ? ", 0x{0:x2}" : "0x{0:x2}", (int)data[j]);
			EmitEOL();
		}
	}

	public override void EmitBytes(Span<uint8> data)
	{
		if (data.IsEmpty)
			return;
		if (data.Length == 1)
		{
			mOutput.AppendF("\t.byte\t{}", data[0]);
			EmitEOL();
			return;
		}
		if (data[data.Length - 1] == 0)
		{
			mOutput.Append("\t.asciz\t");
			PrintQuotedString(data.Slice(0, data.Length - 1));
		}
		else
		{
			mOutput.Append("\t.ascii\t");
			PrintQuotedString(data);
		}
		EmitEOL();
	}

	public override void EmitIntValue(uint64 value, int size) => EmitValue(MCConstantExpr.Create((.)value, mContext), size);

	public override void EmitValue(MCExpr value, int size)
	{
		switch (size)
		{
		case 1: mOutput.Append("\t.byte\t");
		case 2: mOutput.Append("\t.short\t");
		case 4: mOutput.Append("\t.long\t");
		case 8: mOutput.Append("\t.quad\t");
		default:
			int64 intValue = 0;
			if ((size < 1) || (size > 8) || !value.EvaluateAsAbsolute(out intValue))
				Runtime.FatalError(scope $"cannot emit a value of {size} bytes");
			// Smaller powers of two that add up.
			int emitted = 0;
			while (emitted < size)
			{
				int piece = 4;
				while (piece > size - emitted)
					piece /= 2;
				EmitIntValue(((uint64)intValue >> (emitted * 8)) & (((uint64)1 << (piece * 8)) - 1), piece);
				emitted += piece;
			}
			return;
		}
		value.Print(mOutput, mAsmInfo);
		EmitEOL();
	}

	public override void EmitULEB128Value(MCExpr value)
	{
		if (value.EvaluateAsAbsolute(let intValue))
		{
			EmitULEB128IntValue((.)intValue);
			return;
		}
		mOutput.Append("\t.uleb128 ");
		value.Print(mOutput, mAsmInfo);
		EmitEOL();
	}

	public override void EmitSLEB128Value(MCExpr value)
	{
		if (value.EvaluateAsAbsolute(let intValue))
		{
			EmitSLEB128IntValue(intValue);
			return;
		}
		mOutput.Append("\t.sleb128 ");
		value.Print(mOutput, mAsmInfo);
		EmitEOL();
	}

	public override void EmitFill(MCExpr numBytes, uint8 value)
	{
		if (numBytes.EvaluateAsAbsolute(let count) && (count == 0))
			return;
		mOutput.Append("\t.zero\t");
		numBytes.Print(mOutput, mAsmInfo);
		if (value != 0)
			mOutput.AppendF(",{}", value);
		EmitEOL();
	}

	public override void EmitFill(MCExpr numValues, int size, int64 value)
	{
		mOutput.Append("\t.fill\t");
		numValues.Print(mOutput, mAsmInfo);
		mOutput.AppendF(", {}, 0x{:x}", size, (uint32)value);
		EmitEOL();
	}

	public override void EmitValueToAlignment(uint64 alignment, int64 fill = 0, int fillLength = 1, uint64 maxBytesToEmit = 0)
	{
		switch (fillLength)
		{
		case 1: mOutput.Append("\t.p2align\t");
		case 2: mOutput.Append(".p2alignw ");
		case 4: mOutput.Append(".p2alignl ");
		default: Runtime.FatalError(scope $"cannot align with a value of {fillLength} bytes");
		}
		mOutput.AppendF("{}, 0x{:x}", Log2(alignment), (uint64)fill & (((uint64)1 << (fillLength * 8)) - 1));
		if (maxBytesToEmit != 0)
			mOutput.AppendF(", {}", maxBytesToEmit);
		EmitEOL();
	}

	static int Log2(uint64 alignment)
	{
		if (!MathExtras.IsPowerOf2(alignment))
			Runtime.FatalError(scope $"alignment {alignment} is not a power of 2");
		int result = 0;
		while (((uint64)1 << result) != alignment)
			result++;
		return result;
	}

	public override void EmitCodeAlignment(uint64 alignment, uint64 maxBytesToEmit = 0)
	{
		mOutput.AppendF("\t.p2align\t{}", Log2(alignment));
		if (maxBytesToEmit != 0)
			mOutput.AppendF(", , {}", maxBytesToEmit);
		EmitEOL();
	}

	public override void EmitValueToOffset(MCExpr offset, uint8 value)
	{
		mOutput.Append(".org ");
		offset.Print(mOutput, mAsmInfo);
		mOutput.AppendF(", {}", value);
		EmitEOL();
	}

	public override void EmitFileDirective(StringView fileName)
	{
		mOutput.Append("\t.file\t");
		PrintQuotedString(.((.)fileName.Ptr, fileName.Length));
		EmitEOL();
	}

	public override Result<int> TryEmitDwarfFileDirective(int number, ref StringView directory, ref StringView fileName, uint8[16]? checksum = null,
		StringView? source = null, int unitID = 0)
	{
		let files = mContext.GetDwarfLineTable(unitID).mHeader.mFiles;
		let count = files.Count;
		let result = Try!(base.TryEmitDwarfFileDirective(number, ref directory, ref fileName, checksum, source, unitID));
		// Files that are known already have a directive.
		if (files.Count != count)
			PrintDwarfFile(result, directory, fileName, checksum, source);
		return result;
	}

	public override void EmitDwarfFile0Directive(StringView directory, StringView fileName, uint8[16]? checksum, StringView? source, int unitID = 0)
	{
		// .file 0 is new for DWARF v5.
		if (mContext.mDwarfVersion < 5)
			return;
		base.EmitDwarfFile0Directive(directory, fileName, checksum, source, unitID);
		PrintDwarfFile(0, directory, fileName, checksum, source);
	}

	void PrintDwarfFile(int number, StringView directory, StringView fileName, uint8[16]? checksum, StringView? source)
	{
		mOutput.AppendF($"\t.file\t{number} ");
		if (!directory.IsEmpty)
		{
			PrintQuotedString(.((.)directory.Ptr, directory.Length));
			mOutput.Append(' ');
		}
		PrintQuotedString(.((.)fileName.Ptr, fileName.Length));
		if (checksum.HasValue)
		{
			mOutput.Append(" md5 0x");
			for (let byte in checksum.Value)
				byte.ToString(mOutput, "x2", null);
		}
		if (source.HasValue)
		{
			mOutput.Append(" source ");
			PrintQuotedString(.((.)source.Value.Ptr, source.Value.Length));
		}
		EmitEOL();
	}

	public override void EmitDwarfLocDirective(MCDwarfLoc loc, StringView fileName = "", StringView comment = "")
	{
		mOutput.AppendF($"\t.loc\t{loc.mFileNum} {loc.mLine} {loc.mColumn}");
		if ((loc.mFlags & MCDwarfLoc.cBasicBlock) != 0)
			mOutput.Append(" basic_block");
		if ((loc.mFlags & MCDwarfLoc.cPrologueEnd) != 0)
			mOutput.Append(" prologue_end");
		if ((loc.mFlags & MCDwarfLoc.cEpilogueBegin) != 0)
			mOutput.Append(" epilogue_begin");
		if (((loc.mFlags ^ mContext.mCurrentDwarfLoc.mFlags) & MCDwarfLoc.cIsStmt) != 0)
			mOutput.Append(((loc.mFlags & MCDwarfLoc.cIsStmt) != 0) ? " is_stmt 1" : " is_stmt 0");
		if (loc.mIsa != 0)
			mOutput.AppendF($" isa {loc.mIsa}");
		if (loc.mDiscriminator != 0)
			mOutput.AppendF($" discriminator {loc.mDiscriminator}");
		if (mIsVerbose)
		{
			mOutput.Append(' ', Math.Max(cCommentColumn - Column, 1));
			mOutput.Append("# ");
			if (comment.IsEmpty)
				mOutput.AppendF($"{fileName}:{loc.mLine}:{loc.mColumn}");
			else
				mOutput.Append(comment);
		}
		EmitEOL();
		base.EmitDwarfLocDirective(loc, fileName, comment);
	}

	public override void EmitDwarfLocLabelDirective(StringView name)
	{
		mOutput.Append("\t.loc_label\t", name);
		EmitEOL();
	}

	/// The assembler puts all compile units into one line table.
	public override MCSymbol GetDwarfLineTableSymbol(int unitID) => base.GetDwarfLineTableSymbol(0);

	public override void EmitCFISections(bool hasEHFrame, bool hasDebugFrame)
	{
		base.EmitCFISections(hasEHFrame, hasDebugFrame);
		mOutput.Append("\t.cfi_sections ");
		if (hasEHFrame)
			mOutput.Append(hasDebugFrame ? ".eh_frame, " : ".eh_frame");
		if (hasDebugFrame)
			mOutput.Append(".debug_frame");
		EmitEOL();
	}

	public override void Finish()
	{
		base.Finish();
		mContext.mGenDwarf?.Emit(this);
		// Something refers to the line table: say where the assembler has to put it.
		if (!mContext.mDwarfLineTables.IsEmpty && (mContext.mDwarfLineTables[0].mHeader.mLabel != null))
		{
			SwitchSection(mContext.ObjectFileInfo.DwarfLineSection);
			EmitLabel(mContext.mDwarfLineTables[0].mHeader.mLabel);
		}
	}

	public override void EmitIdent(StringView text)
	{
		mOutput.Append("\t.ident\t");
		PrintQuotedString(.((.)text.Ptr, text.Length));
		EmitEOL();
	}

	public override void EmitPseudoProbe(uint64 guid, uint64 index, uint64 type, uint64 attributes, uint64 discriminator, Span<MCInlineSite> inlineStack,
		MCSymbol func)
	{
		mOutput.AppendF($"\t.pseudoprobe\t{guid} {index} {type} {attributes}");
		if (discriminator != 0)
			mOutput.AppendF($" {discriminator}");
		for (let site in inlineStack)
			mOutput.AppendF($" @ {site.mGuid}:{site.mProbe}");
		mOutput.Append(' ');
		mContext.mAsmInfo.PrintName(mOutput, func.mName);
		EmitEOL();
	}

	public override void EmitAddrsig()
	{
		mOutput.Append("\t.addrsig");
		EmitEOL();
	}

	public override void EmitAddrsigSymbol(MCSymbol symbol)
	{
		mOutput.Append("\t.addrsig_sym ");
		mContext.mAsmInfo.PrintName(mOutput, symbol.mName);
		EmitEOL();
	}

	public override void EmitCGProfileEntry(MCSymbol from, MCSymbol to, uint64 count)
	{
		mOutput.Append("\t.cg_profile ");
		mContext.mAsmInfo.PrintName(mOutput, from.mName);
		mOutput.Append(", ");
		mContext.mAsmInfo.PrintName(mOutput, to.mName);
		mOutput.AppendF($", {count}");
		EmitEOL();
	}

	public override void EmitIntValueInHex(uint64 value, int size) =>
		EmitValue(MCConstantExpr.Create((.)value, mContext, MCConstantExpr.cHexWithoutPadding), size);
	public override void EmitIntValueInHexWithPadding(uint64 value, int size) => EmitValue(MCConstantExpr.Create((.)value, mContext, (.)size), size);

	void CommentEncoding(MCInst instruction)
	{
		let bytes = scope List<uint8>();
		let fixups = scope List<MCFixup>();
		mEmitter.EncodeInstruction(instruction, bytes, fixups);
		// If we are showing fixups, create symbolic markers in the encoded representation.
		mComments.Append("encoding: [");
		for (int i < bytes.Count)
		{
			if (i != 0)
				mComments.Append(',');
			var marker = '\0';
			for (int n < fixups.Count)
			{
				if ((i >= fixups[n].mOffset) && (i < fixups[n].mOffset + mBackend.GetFixupSize(fixups[n].mKind)))
					marker = (char8)('A' + n);
			}
			if ((marker == '\0') || (bytes[i] != 0))
				mComments.AppendF("0x{:x2}", bytes[i]);
			if (marker != '\0')
				mComments.AppendF((bytes[i] != 0) ? "'{}'" : "{}", marker);
		}
		mComments.Append("]\n");
		for (int n < fixups.Count)
		{
			mComments.AppendF("  fixup {} - offset: {}, value: ", (char8)('A' + n), fixups[n].mOffset);
			fixups[n].mValue.Print(mComments, mAsmInfo);
			if (FixupKind.IsRelocation(fixups[n].mKind))
				mComments.AppendF(", relocation type: {}\n", fixups[n].mKind);
			else
				mComments.AppendF(", kind: {}\n", mBackend.GetFixupName(fixups[n]));
		}
	}

	public override void EmitInstruction(MCInst instruction)
	{
		// Show the encoding in a comment if we have a code emitter.
		if ((mEmitter != null) && mIsVerbose)
			CommentEncoding(instruction);
		mInstPrinter.PrintInst(instruction, mOutput);
		if (!mComments.IsEmpty && !mComments.EndsWith('\n'))
			mComments.Append('\n');
		EmitEOL();
	}

	protected override void EmitCFIStartProcImpl(MCDwarfFrameInfo frame)
	{
		mOutput.Append(frame.mIsSimple ? "\t.cfi_startproc simple" : "\t.cfi_startproc");
		EmitEOL();
	}

	protected override void EmitCFIEndProcImpl(MCDwarfFrameInfo frame)
	{
		mOutput.Append("\t.cfi_endproc");
		EmitEOL();
	}

	void PrintDwarfRegister(int register)
	{
		let found = mContext.mRegisterInfo.GetRegisterFromDwarf(register);
		if (found != 0)
			mInstPrinter.PrintRegName(mOutput, found);
		else
			register.ToString(mOutput);
	}

	protected override void EmitCFIInstruction(MCCFIInstruction instruction)
	{
		mixin PrintRegister(StringView directive)
		{
			mOutput.Append(directive);
			PrintDwarfRegister(instruction.mRegister);
		}

		mixin PrintRegisterAndOffset(StringView directive)
		{
			PrintRegister!(directive);
			mOutput.AppendF(", {}", instruction.mOffset);
		}

		switch (instruction.mOperation)
		{
		case .SameValue: PrintRegister!("\t.cfi_same_value ");
		case .RememberState: mOutput.Append("\t.cfi_remember_state");
		case .RestoreState: mOutput.Append("\t.cfi_restore_state");
		case .Offset: PrintRegisterAndOffset!("\t.cfi_offset ");
		case .DefCfaRegister: PrintRegister!("\t.cfi_def_cfa_register ");
		case .DefCfaOffset: mOutput.AppendF("\t.cfi_def_cfa_offset {}", instruction.mOffset);
		case .DefCfa: PrintRegisterAndOffset!("\t.cfi_def_cfa ");
		case .RelOffset: PrintRegisterAndOffset!("\t.cfi_rel_offset ");
		case .AdjustCfaOffset: mOutput.AppendF("\t.cfi_adjust_cfa_offset {}", instruction.mOffset);
		case .Escape: PrintEscape(instruction.mBytes);
		case .Restore: PrintRegister!("\t.cfi_restore ");
		case .Undefined: PrintRegister!("\t.cfi_undefined ");
		case .Register:
			PrintRegister!("\t.cfi_register ");
			mOutput.Append(", ");
			PrintDwarfRegister(instruction.mRegister2);
		case .GnuArgsSize:
			let bytes = scope List<uint8>();
			bytes.Add(MCDwarf.DW_CFA_GNU_args_size);
			LEB128.EncodeULEB128((.)instruction.mOffset, bytes);
			PrintEscape(bytes);
		case .ValOffset: PrintRegisterAndOffset!("\t.cfi_val_offset ");
		case .WindowSave: mOutput.Append("\t.cfi_window_save");
		case .DefAspaceCfa:
			PrintRegisterAndOffset!("\t.cfi_llvm_def_aspace_cfa ");
			mOutput.AppendF(", {}", instruction.mRegister2);
		case .Label:
			mOutput.Append("\t.cfi_label ");
			PrintSymbol(instruction.mCFILabel);
		}
		EmitEOL();
		base.EmitCFIInstruction(instruction);
	}

	void PrintEscape(Span<uint8> bytes)
	{
		mOutput.Append("\t.cfi_escape ");
		for (int i < bytes.Length)
			mOutput.AppendF("{}0x{:x2}", (i == 0) ? "" : ", ", bytes[i]);
	}

	void PrintCFISymbol(StringView directive, int encoding, MCSymbol symbol)
	{
		mOutput.AppendF("{}{}, ", directive, encoding);
		PrintSymbol(symbol);
		EmitEOL();
	}

	public override void EmitCFIPersonality(MCSymbol symbol, int encoding)
	{
		base.EmitCFIPersonality(symbol, encoding);
		PrintCFISymbol("\t.cfi_personality ", encoding, symbol);
	}

	public override void EmitCFILsda(MCSymbol symbol, int encoding)
	{
		base.EmitCFILsda(symbol, encoding);
		PrintCFISymbol("\t.cfi_lsda ", encoding, symbol);
	}

	public override void EmitCFISignalFrame()
	{
		base.EmitCFISignalFrame();
		mOutput.Append("\t.cfi_signal_frame");
		EmitEOL();
	}

	public override void EmitCFIReturnColumn(int register)
	{
		base.EmitCFIReturnColumn(register);
		mOutput.Append("\t.cfi_return_column ");
		PrintDwarfRegister(register);
		EmitEOL();
	}
}
