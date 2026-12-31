// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/tools/llvm-readobj/DwarfCFIEHPrinter.h
using System;
using BeefLLVM.BinaryFormat;
using BeefLLVM.DebugInfo;
using BeefLLVM.Object;
using BeefLLVM.Support;

namespace blreadobj;

extension ELFDumper
{
	public void PrintUnwindInfo()
	{
		if ((Machine == ELF.EM_ARM) && !mELF.mIs64 && mELF.mIsLE)
			PrintARMUnwindInfo();
		for (let segment in Unwrap(mELF.Segments()))
		{
			if (segment.mType != ELF.PT_GNU_EH_FRAME)
				continue;
			if (segment.mMemSize != segment.mFileSize)
				Fail("p_memsz does not match p_filesz for GNU_EH_FRAME");
			PrintEHFrameHeader(segment);
			break;
		}
		for (let section in Sections)
		{
			if (Unwrap(mELF.SectionName(section)) == ".eh_frame")
				PrintEHFrame(section);
		}
	}

	void PrintEHFrameHeader(ELFSegment segment)
	{
		W.ObjectBegin("EHFrameHeader");
		let start = segment.mVAddr;
		W.StartLine().Write("Address: ").Hex(start).Write('\n');
		W.StartLine().Write("Offset: ").Hex(segment.mOffset).Write('\n');
		W.StartLine().Write("Size: ").Hex(segment.mMemSize).Write('\n');
		for (let section in Sections)
		{
			if (section.mAddr == start)
			{
				W.Text("Corresponding Section", Unwrap(mELF.SectionName(section)));
				break;
			}
		}
		let data = DataExtractor(Unwrap(mELF.SegmentContents(segment)), mELF.mIsLE, (.)mELF.WordSize);

		W.ObjectBegin("Header");
		uint64 offset = 0;
		let version = data.U8(ref offset);
		W.Number("version", version);
		if (version != 1)
			Fail("only version 1 of .eh_frame_hdr is supported");
		void CheckEncoding(uint32 encoding, StringView name, uint32 expected)
		{
			W.StartLine().Write(name).Write(": ").Hex(encoding).Write('\n');
			if (encoding != expected)
				Fail(Text("unexpected encoding {}", name));
		}
		CheckEncoding(data.U8(ref offset), "eh_frame_ptr_enc", Dwarf.DW_EH_PE_pcrel | Dwarf.DW_EH_PE_sdata4);
		CheckEncoding(data.U8(ref offset), "fde_count_enc", Dwarf.DW_EH_PE_udata4);
		CheckEncoding(data.U8(ref offset), "table_enc", Dwarf.DW_EH_PE_datarel | Dwarf.DW_EH_PE_sdata4);
		W.StartLine().Write("eh_frame_ptr: ").Hex((uint64)data.Signed(ref offset, 4) &+ start &+ 4).Write('\n');
		let count = data.U32(ref offset);
		W.Number("fde_count", count);
		uint64 previous = 0;
		for (uint32 i = 0; (offset + 8 <= segment.mMemSize) && (i < count); i++)
		{
			W.ObjectBegin(scope $"entry {i}");
			let location = (uint64)data.Signed(ref offset, 4) &+ start;
			W.StartLine().Write("initial_location: ").Hex(location).Write('\n');
			W.StartLine().Write("address: ").Hex((uint64)data.Signed(ref offset, 4) &+ start).Write('\n');
			if (location < previous)
				Fail("initial_location is out of order");
			previous = location;
			W.ObjectEnd();
		}
		W.ObjectEnd();
		W.ObjectEnd();
	}

	void PrintEHFrame(ELFSection section)
	{
		let start = section.mAddr;
		W.StartLine().Write(".eh_frame section at offset ").Hex(section.mOffset).Write(" address ").Hex(start).Write(":\n");
		W.mIndent++;
		Unwrap(mELF.Contents(section));
		void Print(StringView kind, StringView text)
		{
			let lines = scope String();
			for (let part in text.Split(DWARFContext.cSeparator))
				lines.Append(kind, ": ", part, "\n");
			mCommand.WriteError(lines);
		}
		let context = scope DWARFContext(mObject, mObject.mName, scope (error) => Print("error", error), scope (warning) => Print("warning", warning));
		let frames = scope DWARFDebugFrame(context, true, start);
		if (frames.Parse(.(context.mObject, context.mObject.mEHFrame, (.)mELF.WordSize)) case .Err(let error))
			Fail(error);
		for (let entry in frames.mEntries)
		{
			uint64? location = null;
			let stream = W.StartLine().Write("[").Hex(start &+ entry.mOffset);
			if (let cie = entry as DWARFCIE)
			{
				stream.Write("] CIE length=").Dec(cie.mLength).Write('\n');
				W.mIndent++;
				W.Number("version", cie.mVersion);
				W.Text("augmentation", cie.mAugmentation);
				W.Number("code_alignment_factor", cie.mProgram.mCodeAlign);
				W.SNumber("data_alignment_factor", cie.mProgram.mDataAlign);
				W.Number("return_address_register", cie.mReturnAddressRegister);
			}
			else
			{
				let fde = (DWARFFDE)entry;
				stream.Write("] FDE length=").Dec(fde.mLength).Write(" cie=[").Hex(start &+ ((fde.mCIE == null) ? 0 : fde.mCIE.mOffset)).Write("]\n");
				W.mIndent++;
				location = fde.mInitialLocation;
				W.StartLine().Write("initial_location: ").Hex(fde.mInitialLocation).Write('\n');
				W.StartLine().Write("address_range: ").Hex(fde.mAddressRange).Write(" (end : ").Hex(fde.mInitialLocation &+ fde.mAddressRange).Write(")\n");
			}
			OS.Write('\n');
			W.StartLine().Write("Program:\n");
			W.mIndent++;
			var options = DIDumpOptions();
			options.mIsEH = true;
			entry.mProgram.Dump(OS, options, location, W.mIndent);
			W.Unindent();
			W.Unindent();
			OS.Write('\n');
		}
		W.Unindent();
	}
}
