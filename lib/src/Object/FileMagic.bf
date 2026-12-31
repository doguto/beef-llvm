// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/BinaryFormat/Magic.cpp and parts of llvm/lib/Object/{Binary.cpp,ObjectFile.cpp,Error.cpp}
using System;

namespace BeefLLVM.Object;

/// The formats that the first bytes of a file tell apart. Only ELF files and archives can be read.
enum FileMagic
{
	case Unknown, Bitcode, ClangAST, Archive, ELF, GOFF, MachO, MachOUniversal, COFFCLGL, COFF, COFFImportLibrary, PECOFF, WindowsResource,
		XCOFF, Wasm, PDB, TAPI, CUDAFatBinary, OffloadBinary, OffloadBundle, OffloadBundleCompressed, DXContainer, SPIRV, Minidump;

	public const String cInvalidFileType = "The file was not recognized as a valid object file";
	public const String cParseFailed = "Invalid data was encountered while parsing the file";

	public static Self Identify(Span<uint8> data)
	{
		if (data.Length < 4)
			return .Unknown;
		let text = StringView((char8*)data.Ptr, data.Length);
		let second = data[1];
		switch (data[0])
		{
		case 0x00:
			if ((second == 0) && (data[2] == 0xFF) && (data[3] == 0xFF))
			{
				if (data.Length < 28)
					return .COFFImportLibrary;
				uint8[16] bigObj = .(0xC7, 0xA1, 0xBA, 0xD1, 0xEE, 0xBA, 0xA9, 0x4B, 0xAF, 0x20, 0xFA, 0xF6, 0x6A, 0xA4, 0xDC, 0xB8);
				uint8[16] clGL = .(0x38, 0xFE, 0xB3, 0x0C, 0xA5, 0xD9, 0xAB, 0x4D, 0xAC, 0x9B, 0xD6, 0xB6, 0x22, 0x26, 0x53, 0xC2);
				if (Internal.MemCmp(data.Ptr + 12, &bigObj, 16) == 0)
					return .COFF;
				return (Internal.MemCmp(data.Ptr + 12, &clGL, 16) == 0) ? .COFFCLGL : .COFFImportLibrary;
			}
			if (text.StartsWith("\0\0\0\0\x20\0\0\0\xFF\xFF\0\0\xFF\xFF\0\0"))
				return .WindowsResource;
			if (second == 0)
				return .COFF;
			if (text.StartsWith("\0asm"))
				return .Wasm;
		case 0x01:
			if ((second == 0xDF) || (second == 0xF7))
				return .XCOFF;
		case 0x03:
			if ((second == 0xF0) && (data[2] == 0))
				return .GOFF;
			if ((second == 0x02) && (data[2] == 0x23) && (data[3] == 0x07))
				return .SPIRV;
		case 0x07:
			if ((second == 0x23) && (data[2] == 0x02) && (data[3] == 0x03))
				return .SPIRV;
		case 0x10:
			if ((second == 0xFF) && (data[2] == 0x10) && (data[3] == 0xAD))
				return .OffloadBinary;
		case 0xDE:
			if ((second == 0xC0) && (data[2] == 0x17) && (data[3] == 0x0B))
				return .Bitcode;
		case (.)'B':
			if ((second == (.)'C') && (data[2] == 0xC0) && (data[3] == 0xDE))
				return .Bitcode;
		case (.)'C':
			if (text.StartsWith("CCOB"))
				return .OffloadBundleCompressed;
			if (text.StartsWith("CPCH"))
				return .ClangAST;
		case (.)'!':
			if (text.StartsWith("!<arch>\n") || text.StartsWith("!<thin>\n"))
				return .Archive;
		case (.)'<':
			if (text.StartsWith("<bigaf>\n"))
				return .Archive;
		case 0x7F:
			if (text.Substring(1).StartsWith("ELF") && (data.Length >= 18))
				return .ELF;
		case 0xCA:
			if ((second == 0xFE) && (data[2] == 0xBA) && ((data[3] == 0xBE) || (data[3] == 0xBF)) && (data.Length >= 8) && (data[7] < 43))
				return .MachOUniversal;
		case 0xFE, 0xCE, 0xCF:
			let isBig = (data[0] == 0xFE) && (second == 0xED) && (data[2] == 0xFA) && ((data[3] == 0xCE) || (data[3] == 0xCF));
			let isLittle = (data[0] != 0xFE) && (second == 0xFA) && (data[2] == 0xED) && (data[3] == 0xFE);
			if ((isBig || isLittle) && (data.Length >= (((isBig ? data[3] : data[0]) == 0xCE) ? 28 : 32)))
			{
				let type = isBig ? (((uint32)data[13] << 12) | ((uint32)data[14] << 8) | data[15]) : (((uint32)data[14] << 12) | ((uint32)data[13] << 8) | data[12]);
				if (((uint16)type >= 1) && ((uint16)type <= 12))
					return .MachO;
			}
		case 0xF0, 0x83, 0x84, 0x66, 0x50, 0x4C, 0xC4, 0x90, 0x68:
			if ((data[0] == 0x50) && (second == 0xED) && (data[2] == 0x55) && (data[3] == 0xBA))
				return .CUDAFatBinary;
			if ((second == 0x02) || ((second == 0x01) && (data[0] != 0x90) && (data[0] != 0x68)))
				return .COFF;
		case (.)'M':
			if (text.StartsWith("MZ") && (data.Length >= 0x40))
			{
				let offset = ((uint32)data[0x3F] << 24) | ((uint32)data[0x3E] << 16) | ((uint32)data[0x3D] << 8) | data[0x3C];
				if ((offset < text.Length) && text.Substring(offset).StartsWith("PE\0\0"))
					return .PECOFF;
			}
			if (text.StartsWith("Microsoft C/C++ MSF 7.00\r\n"))
				return .PDB;
			if (text.StartsWith("MDMP"))
				return .Minidump;
		case 0x64:
			if ((second == 0x86) || (second == 0xAA))
				return .COFF;
		case 0x41, 0x4E:
			if (second == 0xA6)
				return .COFF;
		case 0x2D:
			if (text.StartsWith("--- !tapi") || text.StartsWith("---\narchs:"))
				return .TAPI;
		case 0x7B:
			return .TAPI;
		case (.)'D':
			if (text.StartsWith("DXBC"))
				return .DXContainer;
		case (.)'_':
			if (text.StartsWith("__CLANG_OFFLOAD_BUNDLE__\0"))
				return .OffloadBundle;
		default:
		}
		return .Unknown;
	}

	public bool IsELF => this == .ELF;

	/// Why files of this format cannot be read: the message of the upstream code for what no tool takes as an object
	/// file, or the name of a format that is not supported here.
	public void AppendError(String strBuffer)
	{
		StringView format;
		switch (this)
		{
		case .COFF, .COFFImportLibrary, .PECOFF: format = "COFF";
		case .MachO: format = "Mach-O";
		case .MachOUniversal: format = "Mach-O universal";
		case .Wasm: format = "WebAssembly";
		case .XCOFF: format = "XCOFF";
		case .GOFF: format = "GOFF";
		case .WindowsResource: format = "Windows resource";
		case .DXContainer: format = "DXContainer";
		case .Minidump: format = "minidump";
		case .TAPI: format = "TAPI";
		case .OffloadBinary: format = "offload binary";
		default:
			strBuffer.Append(cInvalidFileType);
			return;
		}
		strBuffer.Append(format, " files are not supported");
	}
}
