// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Object/Decompressor.cpp without the decompression
using System;
using BeefLLVM.BinaryFormat;
using BeefLLVM.Support;

namespace BeefLLVM.Object;

/// The header of sections with the flag SHF_COMPRESSED.
struct CompressedSection
{
	public uint32 mType;
	public uint64 mSize, mAlign;

	public static int HeaderSize(ELFFile file) => file.mIs64 ? 24 : 12;

	/// Nothing if the content is too short.
	public static CompressedSection? Read(Span<uint8> content, ELFFile file)
	{
		if (content.Length < HeaderSize(file))
			return null;
		let data = DataExtractor(content, file.mIsLE, (.)file.WordSize);
		var c = DataExtractor.Cursor(0);
		CompressedSection header;
		header.mType = data.U32(ref c);
		if (file.mIs64)
			c.mOffset += 4;
		header.mSize = data.Address(ref c);
		header.mAlign = data.Address(ref c);
		return header;
	}

	/// Why the content cannot be decompressed. No kind of compression is supported yet.
	public static StringView DescribeError(Span<uint8> content, ELFFile file)
	{
		let header = Read(content, file);
		if (header == null)
			return "corrupted compressed section header";
		switch (header.Value.mType)
		{
		case ELF.ELFCOMPRESS_ZLIB: return "zlib compressed sections are not supported";
		case ELF.ELFCOMPRESS_ZSTD: return "zstd compressed sections are not supported";
		default: return file.Text("unsupported compression type ({})", header.Value.mType);
		}
	}
}
