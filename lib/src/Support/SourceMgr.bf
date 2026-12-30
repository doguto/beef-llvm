// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Support/SourceMgr.cpp and llvm/include/llvm/Support/SMLoc.h
using System;
using System.Collections;
using System.IO;

namespace BeefLLVM.Support;

/// A position in a buffer owned by a SourceMgr.
struct SMLoc : this(char8* mPtr)
{
	public bool IsValid => mPtr != null;
}

struct SMRange : this(SMLoc mStart, SMLoc mEnd)
{
	public bool IsValid => mStart.IsValid;
}

/// Owns the source buffers of a parser and formats its diagnostics.
class SourceMgr
{
	public enum DiagKind
	{
		Error,
		Warning,
		Remark,
		Note
	}

	public class Buffer
	{
		public String mName = new .() ~ delete _;
		/// The contents, followed by a NUL.
		public char8[] mText ~ delete _;
		public SMLoc mIncludeLoc;
		List<int32> mNewlines ~ delete _;

		public char8* Start => mText.Ptr;
		public char8* End => mText.Ptr + mText.Count - 1;
		public StringView Contents => .(mText.Ptr, mText.Count - 1);

		/// The 1-based line that holds ptr.
		public int GetLineNumber(char8* ptr)
		{
			if (mNewlines == null)
			{
				mNewlines = new .();
				for (int i < mText.Count - 1)
				{
					if (mText[i] == '\n')
						mNewlines.Add((.)i);
				}
			}
			let offset = ptr - Start;
			int low = 0, high = mNewlines.Count;
			while (low < high)
			{
				let mid = (low + high) / 2;
				if (mNewlines[mid] < offset)
					low = mid + 1;
				else
					high = mid;
			}
			return low + 1;
		}
	}

	const int cTabStop = 8;

	List<Buffer> mBuffers = new .() ~ DeleteContainerAndItems!(_);
	List<String> mIncludeDirs = new .() ~ DeleteContainerAndItems!(_);

	public Buffer MainBuffer => mBuffers[0];

	public void AddIncludeDir(StringView dir)
	{
		mIncludeDirs.Add(new .(dir));
	}

	public Buffer AddBuffer(StringView name, StringView text, SMLoc includeLoc)
	{
		let buffer = new Buffer();
		buffer.mName.Set(name);
		buffer.mText = new char8[text.Length + 1];
		if (text.Length > 0)
			Internal.MemCpy(buffer.mText.Ptr, text.Ptr, text.Length);
		buffer.mIncludeLoc = includeLoc;
		mBuffers.Add(buffer);
		return buffer;
	}

	/// Opens an included file, looking in the include directories if it is not found as named. Null if there is no such file.
	public Buffer AddIncludeFile(StringView fileName, SMLoc includeLoc)
	{
		let path = scope String(fileName);
		let text = scope String();
		bool found = File.Exists(path) && (File.ReadAllText(path, text, true) case .Ok);
		for (int i = 0; !found && (i < mIncludeDirs.Count); i++)
		{
			path.Set(mIncludeDirs[i]);
			if (!path.EndsWith('/') && !fileName.StartsWith('/'))
				path.Append('/');
			path.Append(fileName);
			text.Clear();
			found = File.Exists(path) && (File.ReadAllText(path, text, true) case .Ok);
		}
		return found ? AddBuffer(path, text, includeLoc) : null;
	}

	public Buffer FindBuffer(SMLoc loc)
	{
		for (let buffer in mBuffers)
		{
			if ((loc.mPtr >= buffer.Start) && (loc.mPtr <= buffer.End))
				return buffer;
		}
		return null;
	}

	/// Appends "file:line", with the directory left out.
	public void AppendLocation(String strBuffer, SMLoc loc)
	{
		let buffer = FindBuffer(loc);
		Runtime.Assert(buffer != null, "Invalid location");
		let slash = buffer.mName.LastIndexOf('/');
		strBuffer.AppendF("{}:{}", StringView(buffer.mName, slash + 1), buffer.GetLineNumber(loc.mPtr));
	}

	void AppendIncludeStack(String strBuffer, SMLoc includeLoc)
	{
		if (!includeLoc.IsValid)
			return;
		let buffer = FindBuffer(includeLoc);
		AppendIncludeStack(strBuffer, buffer.mIncludeLoc);
		strBuffer.AppendF("Included from {}:{}:\n", buffer.mName, buffer.GetLineNumber(includeLoc.mPtr));
	}

	/// Appends the text of a diagnostic: where it was included from, the message, and the source line with a caret.
	public void AppendMessage(String strBuffer, SMLoc loc, DiagKind kind, StringView message)
	{
		StringView line = default;
		int column = 0;
		if (loc.IsValid)
		{
			let buffer = FindBuffer(loc);
			Runtime.Assert(buffer != null, "Invalid location");
			AppendIncludeStack(strBuffer, buffer.mIncludeLoc);
			char8* start = loc.mPtr;
			while ((start != buffer.Start) && (start[-1] != '\n') && (start[-1] != '\r'))
				start--;
			char8* end = loc.mPtr;
			while ((end != buffer.End) && (*end != '\n') && (*end != '\r'))
				end++;
			line = .(start, end - start);
			column = loc.mPtr - start;
			strBuffer.AppendF("{}:{}:{}: ", (buffer.mName == "-") ? "<stdin>" : buffer.mName, buffer.GetLineNumber(loc.mPtr), column + 1);
		}
		else
			strBuffer.Append("<unknown>:0: ");
		strBuffer.Append(KindLabel(kind), message);
		strBuffer.Append('\n');
		if (!loc.IsValid)
			return;

		bool ascii = true;
		int outColumn = 0;
		for (let c in line.RawChars)
		{
			ascii &= (uint8)c < 0x80;
			if (c != '\t')
			{
				strBuffer.Append(c);
				outColumn++;
				continue;
			}
			repeat
			{
				strBuffer.Append(' ');
				outColumn++;
			}
			while (outColumn % cTabStop != 0);
		}
		strBuffer.Append('\n');
		if (!ascii)
			return;
		outColumn = 0;
		for (int i < column)
		{
			repeat
			{
				strBuffer.Append(' ');
				outColumn++;
			}
			while ((line[i] == '\t') && (outColumn % cTabStop != 0));
		}
		strBuffer.Append("^\n");
	}

	public static StringView KindLabel(DiagKind kind)
	{
		switch (kind)
		{
		case .Error: return "error: ";
		case .Warning: return "warning: ";
		case .Remark: return "remark: ";
		case .Note: return "note: ";
		}
	}
}
