// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Object/Archive.cpp and llvm/include/llvm/Object/Archive.h
using System;
using System.Collections;
using System.IO;
using BeefLLVM.Support;

namespace BeefLLVM.Object;

/// Reads archives of the GNU, BSD, Darwin and COFF kinds and thin ones. Errors are texts that live as long as this.
class Archive
{
	public enum Kind { case GNU, GNU64, BSD, Darwin64, COFF; }

	public struct Child
	{
		/// The place of the header in the archive.
		public int mOffset;
		/// The size of the header and what follows it, as far as this is in the archive.
		public int mSize;
		public int mStartOfFile;
	}

	const int cHeaderSize = 60;
	const int cMagicSize = 8;

	public readonly Span<uint8> mData;
	public readonly StringView mName;
	public Kind mKind = .GNU;
	public bool mIsThin;
	public StringView mSymbolTable = "", mStringTable = "";
	Child? mFirstRegular;
	public TextArena mText = new .() ~ delete _;

	StringView Data => .((char8*)mData.Ptr, mData.Length);

	this(Span<uint8> data, StringView name)
	{
		mData = data;
		mName = name;
	}

	/// The caller owns the result; a failure appends to error. Neither the data nor the name is copied.
	public static Archive Create(Span<uint8> data, StringView name, String error)
	{
		let archive = new Archive(data, name);
		if (archive.Init() case .Err(let message))
		{
			error.Append(message);
			delete archive;
			return null;
		}
		return archive;
	}

	StringView Malformed(StringView format, params Span<Object> args)
	{
		let text = scope String("truncated or malformed archive (");
		text.AppendF(format, params args);
		text.Append(')');
		return mText.Own(text);
	}

	static bool ParseNumber(StringView text, uint64 radix, out uint64 value)
	{
		value = 0;
		for (let c in text.RawChars)
		{
			let digit = StringExtras.DigitValue(c);
			if ((digit < 0) || (digit >= (.)radix) || (value > (uint64.MaxValue - (.)digit) / radix))
				return false;
			value = value * radix + (.)digit;
		}
		return !text.IsEmpty;
	}

	StringView Field(int header, int start, int size)
	{
		var field = Data.Substring(header + start, size);
		while (field.EndsWith(' '))
			field.RemoveFromEnd(1);
		return field;
	}

	static StringView TrimSpaces(StringView text)
	{
		var result = text;
		while (result.EndsWith(' '))
			result.RemoveFromEnd(1);
		return result;
	}

	StringView Escaped(StringView text)
	{
		let escaped = scope String();
		OutStream.AppendEscaped(escaped, text);
		return mText.Own(escaped);
	}

	public Result<uint64, StringView> NumberField(StringView name, StringView text, int header, uint64 radix = 10)
	{
		if (!ParseNumber(text, radix, let value))
			return .Err(Malformed("characters in {} field in archive member header are not all {} numbers: '{}' for the archive member header at offset {}", name, (radix == 10) ? "decimal" : "octal", text, header));
		return value;
	}

	public Result<uint64, StringView> RawSize(Child child) => NumberField("size", Field(child.mOffset, 48, 10), child.mOffset);
	public Result<uint64, StringView> LastModified(Child child) => NumberField("LastModified", Field(child.mOffset, 16, 12), child.mOffset);
	public Result<uint64, StringView> AccessMode(Child child) => NumberField("AccessMode", Field(child.mOffset, 40, 8), child.mOffset, 8);
	public StringView RawLastModified(Child child) => Field(child.mOffset, 16, 12);

	public Result<uint64, StringView> UID(Child child)
	{
		let text = Field(child.mOffset, 28, 6);
		return text.IsEmpty ? 0 : NumberField("UID", text, child.mOffset);
	}

	public Result<uint64, StringView> GID(Child child)
	{
		let text = Field(child.mOffset, 34, 6);
		return text.IsEmpty ? 0 : NumberField("GID", text, child.mOffset);
	}

	/// The name field of the header.
	public Result<StringView, StringView> RawName(int header)
	{
		let name = Data.Substring(header, 16);
		char8 end;
		if ((mKind == .BSD) || (mKind == .Darwin64))
		{
			if (name[0] == ' ')
				return .Err(Malformed("name contains a leading space for archive member header at offset {}", header));
			end = ' ';
		}
		else
			end = ((name[0] == '/') || (name[0] == '#')) ? ' ' : '/';
		let length = name.IndexOf(end);
		return (length < 0) ? name : name.Substring(0, length);
	}

	/// The name, given the size of the header and the file after it.
	Result<StringView, StringView> Name(int header, uint64 size)
	{
		if (size < 16)
			return .Err(Malformed("archive header truncated before the name field for archive member header at offset {}", header));
		let name = Try!(RawName(header));
		if (name.IsEmpty)
			return name;
		if (name[0] == '/')
		{
			if ((name == "/") || (name == "//") || (name == "/<XFGHASHMAP>/") || (name == "/<ECSYMBOLS>/"))
				return name;
			let digits = TrimSpaces(name.Substring(1));
			if (!ParseNumber(digits, 10, let offset))
				return .Err(Malformed("long name offset characters after the '/' are not all decimal numbers: '{}' for archive member header at offset {}", Escaped(digits), header));
			if (offset >= (.)mStringTable.Length)
				return .Err(Malformed("long name offset {} past the end of the string table for archive member header at offset {}", offset, header));
			let rest = mStringTable.Substring((int)offset);
			if ((mKind == .GNU) || (mKind == .GNU64))
			{
				let end = rest.IndexOf('\n');
				if ((end < 0) || ((int)offset + end < 1) || (mStringTable[(int)offset + end - 1] != '/'))
					return .Err(Malformed("string table at long name offset {} not terminated", offset));
				return rest.Substring(0, Math.Max(end - 1, 0));
			}
			let end = rest.IndexOf('\0');
			return (end < 0) ? rest : rest.Substring(0, end);
		}
		if (name.StartsWith("#1/"))
		{
			let digits = TrimSpaces(name.Substring(3));
			if (!ParseNumber(digits, 10, let length))
				return .Err(Malformed("long name length characters after the #1/ are not all decimal numbers: '{}' for archive member header at offset {}", Escaped(digits), header));
			if ((length > uint64.MaxValue - cHeaderSize) || (cHeaderSize + length > size))
				return .Err(Malformed("long name length: {} extends past the end of the member or archive for archive member header at offset {}", length, header));
			var text = Data.Substring(header + cHeaderSize, (int)length);
			while (text.EndsWith('\0'))
				text.RemoveFromEnd(1);
			return text;
		}
		return name.EndsWith('/') ? name.Substring(0, name.Length - 1) : TrimSpaces(name);
	}

	Result<bool, StringView> IsThinMember(int header)
	{
		let name = Try!(RawName(header));
		return mIsThin && (name != "/") && (name != "//") && (name != "/SYM64/");
	}

	public Result<StringView, StringView> Name(Child child)
	{
		let size = Try!(RawSize(child));
		return Name(child.mOffset, Math.Min(cHeaderSize + size, (uint64)(mData.Length - child.mOffset)));
	}

	/// The size of the member, without the name that BSD archives put in front of it.
	public Result<uint64, StringView> Size(Child child)
	{
		if (mIsThin)
			return RawSize(child);
		return (uint64)Math.Max(child.mSize - child.mStartOfFile, 0);
	}

	Result<Child, StringView> ReadChild(int start)
	{
		let rest = mData.Length - start;
		if (rest < cHeaderSize)
		{
			let message = "remaining size of archive too small for next archive member header ";
			if (Name(start, (.)rest) case .Ok(let name))
				return .Err(Malformed("{}for {}", message, name));
			return .Err(Malformed("{}at offset {}", message, start));
		}
		let terminator = Data.Substring(start + 58, 2);
		if (terminator != "`\n")
		{
			let message = mText.Format("terminator characters in archive member \"{}\" not the correct \"`\\n\" values for the archive member header ", Escaped(terminator));
			if (Name(start, (.)rest) case .Ok(let name))
				return .Err(Malformed("{}for {}", message, name));
			return .Err(Malformed("{}at offset {}", message, start));
		}
		Child child;
		child.mOffset = start;
		child.mSize = cHeaderSize;
		child.mStartOfFile = cHeaderSize;
		if (!Try!(IsThinMember(start)))
			child.mSize = (int)Math.Min(cHeaderSize + (uint64)Try!(RawSize(child)), (uint64)rest);
		let name = Try!(RawName(start));
		if (name.StartsWith("#1/"))
		{
			let digits = TrimSpaces(name.Substring(3));
			if (!ParseNumber(digits, 10, let length))
				return .Err(Malformed("long name length characters after the #1/ are not all decimal numbers: '{}' for archive member header at offset {}", digits, start));
			child.mStartOfFile = (int)Math.Min((uint64)cHeaderSize + Math.Min(length, 1UL << 40), (uint64)Math.Max(child.mSize, cHeaderSize));
		}
		return child;
	}

	public Result<Child?, StringView> First(bool skipInternal = true)
	{
		if (skipInternal)
			return mFirstRegular;
		if (mData.Length == cMagicSize)
			return (Child?)null;
		return (Child?)Try!(ReadChild(cMagicSize));
	}

	public Result<Child?, StringView> Next(Child child)
	{
		uint64 size = cHeaderSize;
		if (!Try!(IsThinMember(child.mOffset)))
			size += Try!(RawSize(child));
		let next = (uint64)child.mOffset &+ ((size &+ 1) & ~1UL);
		if (next == (.)mData.Length)
			return (Child?)null;
		if ((next > (.)mData.Length) || (next <= (.)child.mOffset))
		{
			let message = "offset to next archive member past the end of the archive after member ";
			if (Name(child) case .Ok(let name))
				return .Err(Malformed("{}{}", message, name));
			return .Err(Malformed("{}at offset {}", message, child.mOffset));
		}
		return (Child?)Try!(ReadChild((int)next));
	}

	/// The path of a member of a thin archive, relative to where the archive is.
	public Result<void, StringView> FullName(Child child, String strBuffer)
	{
		let name = Try!(Name(child));
		if (!name.StartsWith('/'))
		{
			let slash = mName.LastIndexOf('/');
			if (slash >= 0)
			{
				strBuffer.Append(mName.Substring(0, Math.Max(slash, 1)));
				if (!strBuffer.EndsWith('/'))
					strBuffer.Append('/');
			}
		}
		strBuffer.Append(name);
		return .Ok;
	}

	/// The contents of a member. For thin archives that is another file, which lives as long as this then.
	public Result<Span<uint8>, StringView> Contents(Child child)
	{
		if (Try!(IsThinMember(child.mOffset)))
		{
			let path = scope String();
			Try!(FullName(child, path));
			return CommandLine.ReadFile(path, mText);
		}
		return mData.Slice(child.mOffset + child.mStartOfFile, Math.Max(child.mSize - child.mStartOfFile, 0));
	}

	/// The contents and the name of a member. An error for the contents starts with the name.
	public Result<Span<uint8>, StringView> Member(Child child, out StringView name)
	{
		name = "";
		name = Try!(Name(child));
		switch (Contents(child))
		{
		case .Ok(let contents): return contents;
		case .Err(let error): return .Err(mText.Format("'{}': {}", name, error));
		}
	}

	/// Reads the special members at the start.
	Result<void, StringView> Init()
	{
		let data = Data;
		if (data.StartsWith("!<thin>\n"))
			mIsThin = true;
		else if (data.StartsWith("<bigaf>\n"))
			return .Err("AIX big archives are not supported");
		else if (!data.StartsWith("!<arch>\n"))
			return .Err("file too small to be an archive");

		Child? child = Try!(First(false));
		if (child == null)
			return .Ok;

		mixin Table()
		{
			let contents = Try!(Contents(child.Value));
			StringView((char8*)contents.Ptr, contents.Length)
		}

		mixin Advance()
		{
			child = Try!(Next(child.Value));
			if (child == null)
				return .Ok;
		}

		var name = Try!(RawName(child.Value.mOffset));
		if ((name == "__.SYMDEF") || (name == "__.SYMDEF_64"))
		{
			mKind = (name == "__.SYMDEF") ? .BSD : .Darwin64;
			mSymbolTable = Table!();
			Advance!();
			mFirstRegular = child;
			return .Ok;
		}
		if (name.StartsWith("#1/"))
		{
			mKind = .BSD;
			name = Try!(Name(child.Value));
			if ((name == "__.SYMDEF SORTED") || (name == "__.SYMDEF") || (name == "__.SYMDEF_64 SORTED") || (name == "__.SYMDEF_64"))
			{
				if (name.StartsWith("__.SYMDEF_64"))
					mKind = .Darwin64;
				mSymbolTable = Table!();
				Advance!();
			}
			mFirstRegular = child;
			return .Ok;
		}

		bool has64SymTable = false;
		if ((name == "/") || (name == "/SYM64/"))
		{
			mSymbolTable = Table!();
			has64SymTable = name == "/SYM64/";
			Advance!();
			name = Try!(RawName(child.Value.mOffset));
		}
		if (name == "//")
		{
			mKind = has64SymTable ? .GNU64 : .GNU;
			mStringTable = Table!();
			Advance!();
			mFirstRegular = child;
			return .Ok;
		}
		if (!name.StartsWith('/'))
		{
			mKind = has64SymTable ? .GNU64 : .GNU;
			mFirstRegular = child;
			return .Ok;
		}
		if (name != "/")
			return .Err(FileMagic.cParseFailed);
		mKind = .COFF;
		mSymbolTable = Table!();
		Advance!();
		name = Try!(RawName(child.Value.mOffset));
		if (name == "//")
		{
			mStringTable = Table!();
			Advance!();
			name = Try!(RawName(child.Value.mOffset));
		}
		if (name == "/<ECSYMBOLS>/")
			Advance!();
		mFirstRegular = child;
		return .Ok;
	}

	/// The names of the symbol table with the places of the members that define them.
	public Result<void, StringView> Symbols(List<(StringView name, uint64 member)> symbols)
	{
		if (mSymbolTable.IsEmpty)
			return .Ok;
		let isBig = (mKind == .GNU) || (mKind == .GNU64);
		let data = DataExtractor(.((uint8*)mSymbolTable.Ptr, mSymbolTable.Length), !isBig);
		var c = DataExtractor.Cursor(0);
		uint64 Table(uint64 start, uint64 index, int size)
		{
			var offset = start + index * (uint64)size;
			return data.Unsigned(ref offset, size);
		}

		mixin Name(uint64 offset)
		{
			var place = offset;
			data.CStr(ref place)
		}

		switch (mKind)
		{
		case .GNU, .GNU64:
			let size = (mKind == .GNU) ? 4 : 8;
			let count = data.Unsigned(ref c, size);
			if (count > (.)(mSymbolTable.Length / size))
				return .Err(Malformed("the symbol table is too small for {} symbols", count));
			var name = (uint64)size * (count + 1);
			for (uint64 i < count)
			{
				let text = data.CStr(ref name);
				symbols.Add((text, Table((.)size, i, size)));
			}
		case .BSD, .Darwin64:
			let size = (mKind == .BSD) ? 4 : 8;
			let pair = (uint64)size * 2;
			let bytes = data.Unsigned(ref c, size);
			if (bytes > (.)mSymbolTable.Length)
				return .Err(Malformed("the symbol table is too small for {} symbols", bytes / pair));
			let count = bytes / pair;
			let strings = (uint64)size + count * pair + (uint64)size;
			for (uint64 i < count)
				symbols.Add((Name!(strings &+ Table((.)size, 2 * i, size)), Table((.)size, 2 * i + 1, size)));
		case .COFF:
			let members = data.U32(ref c);
			c.mOffset += (uint64)members * 4;
			let count = data.U32(ref c);
			let indices = c.mOffset;
			if (c.HasFailed || (count > (.)(mSymbolTable.Length / 2)))
				return .Err(Malformed("the symbol table is too small for {} symbols", count));
			var name = indices + (uint64)count * 2;
			for (uint64 i < count)
			{
				let text = data.CStr(ref name);
				let index = Table(indices, i, 2);
				if ((index == 0) || (index > members))
					return .Err(FileMagic.cParseFailed);
				symbols.Add((text, Table(4, index - 1, 4)));
			}
		}
		return .Ok;
	}

	/// The member whose header is at a place that the symbol table names.
	public Result<Child, StringView> MemberAt(uint64 offset)
	{
		if (offset > (.)mData.Length)
			return .Err(Malformed("the symbol table refers to a member at offset {}, which is past the end of the archive", offset));
		return ReadChild((int)offset);
	}
}
