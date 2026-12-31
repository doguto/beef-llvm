// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of parts of llvm/lib/Option/OptTable.cpp and llvm/lib/Support/{WithColor.cpp,MemoryBuffer.cpp}
using System;
using System.Collections;
using System.IO;

namespace BeefLLVM.Support;

/// What the command line tools have in common: options, messages and input files.
class CommandLine
{
	enum Kind { case Flag, Joined, Separate, JoinedOrSeparate; }

	class Option
	{
		public String mSpelling ~ delete _;
		public StringView mName;
		public Kind mKind;
	}

	/// The name the tool was called by.
	public String mTool = new .() ~ delete _;
	public OutStream mOut = new .() ~ delete _;
	public List<StringView> mInputs = new .() ~ delete _;
	/// The options in their order, with the value or an empty text.
	public List<(StringView name, StringView value)> mArgs = new .() ~ delete _;
	public TextArena mText = new .() ~ delete _;
	List<Option> mOptions = new .() ~ DeleteContainerAndItems!(_);

	/// Each line of table has the spellings of an option; the first, without dashes, is its name. A spelling that ends
	/// with = or * takes the rest of the argument as its value, and one that ends with _ or * the next argument.
	/// Options of one letter that take no value can share a dash.
	public this(StringView table)
	{
		let text = scope String();
		if (File.ReadAllText("/proc/self/cmdline", text) case .Ok)
		{
			let end = text.IndexOf('\0');
			mTool.Append((end < 0) ? text : StringView(text, 0, end));
		}
		for (var line in table.Split('\n'))
		{
			line.Trim();
			StringView name = default;
			for (var spelling in line.Split(' ', .RemoveEmptyEntries))
			{
				let option = new Option();
				switch (spelling[spelling.Length - 1])
				{
				case '=': option.mKind = .Joined;
				case '_': option.mKind = .Separate;
				case '*': option.mKind = .JoinedOrSeparate;
				default: option.mKind = .Flag;
				}
				if ((option.mKind == .Separate) || (option.mKind == .JoinedOrSeparate))
					spelling.RemoveFromEnd(1);
				option.mSpelling = new String(spelling);
				if (name.Ptr == null)
				{
					name = option.mSpelling;
					if (name.EndsWith('='))
						name.RemoveFromEnd(1);
					while (name.StartsWith('-'))
						name.RemoveFromStart(1);
				}
				option.mName = name;
				mOptions.Add(option);
			}
		}
	}

	/// The numbers that upstream's tools accept: with 0x, 0b or 0o in front, or octal ones that start with a zero.
	public static bool ParseNumber(StringView text, out uint64 value)
	{
		value = 0;
		var digits = text;
		uint64 radix = 10;
		if ((digits.Length > 1) && (digits[0] == '0'))
		{
			switch (digits[1].ToLower)
			{
			case 'x': radix = 16;
			case 'b': radix = 2;
			case 'o': radix = 8;
			default:
				if (digits[1].IsDigit)
					radix = 8;
			}
			digits.RemoveFromStart(((radix == 8) && digits[1].IsDigit) ? 1 : (radix == 10) ? 0 : 2);
		}
		if (digits.IsEmpty)
			return false;
		for (let c in digits.RawChars)
		{
			let digit = (uint64)StringExtras.DigitValue(c);
			if ((digit >= radix) || (value > (uint64.MaxValue - digit) / radix))
				return false;
			value = value * radix + digit;
		}
		return true;
	}

	public void Parse(Span<String> args)
	{
		for (int i = 0; i < args.Length; i++)
		{
			StringView arg = args[i];
			if (!arg.StartsWith('-') || (arg == "-"))
			{
				mInputs.Add(arg);
				continue;
			}
			while (true)
			{
				Option best = null;
				for (let option in mOptions)
				{
					let isMatch = ((option.mKind == .Joined) || (option.mKind == .JoinedOrSeparate)) ? arg.StartsWith(option.mSpelling) : (arg == option.mSpelling);
					if (isMatch && ((best == null) || (option.mSpelling.Length > best.mSpelling.Length)))
						best = option;
				}
				if (best != null)
				{
					var value = arg.Substring(best.mSpelling.Length);
					if ((best.mKind == .Separate) || ((best.mKind == .JoinedOrSeparate) && value.IsEmpty))
					{
						if (++i >= args.Length)
							Fail(mText.Format("{}: missing argument", arg));
						value = args[i];
					}
					mArgs.Add((best.mName, value));
					break;
				}
				if ((arg.Length > 2) && (arg[1] != '-'))
				{
					for (let option in mOptions)
					{
						if ((option.mKind == .Flag) && (option.mSpelling.Length == 2) && (option.mSpelling[1] == arg[1]))
							best = option;
					}
				}
				if (best == null)
					Fail(mText.Format("unknown argument '{}'", arg));
				mArgs.Add((best.mName, ""));
				let rest = mText.Format("-{}", arg.Substring(2));
				arg = rest;
			}
		}
	}

	public bool Has(StringView name)
	{
		for (let arg in mArgs)
		{
			if (arg.name == name)
				return true;
		}
		return false;
	}

	/// The last value of an option.
	public StringView Value(StringView name, StringView fallback = default)
	{
		for (let arg in mArgs.Reversed)
		{
			if (arg.name == name)
				return arg.value;
		}
		return fallback;
	}

	public void Values(StringView name, List<StringView> values)
	{
		for (let arg in mArgs)
		{
			if (arg.name == name)
				values.Add(arg.value);
		}
	}

	public void PrintHelp(StringView overview, StringView usage, StringView table)
	{
		mOut.Write("OVERVIEW: ").Write(overview).Write("\n\nUSAGE: ").Write(mTool).Write(usage).Write("\n\nOPTIONS:\n");
		for (var line in table.Split('\n'))
		{
			line.Trim();
			if (!line.IsEmpty)
				mOut.Write("  ").Write(line).Write('\n');
		}
	}

	/// What was written so far appears before the text.
	public void WriteError(StringView text)
	{
		mOut.Flush();
		OutStream.WriteFile(2, text);
	}

	public void Error(StringView message) => WriteError(scope String()..Append(mTool, ": error: ", message, "\n"));
	public void Warning(StringView message) => WriteError(scope String()..Append(mTool, ": warning: ", message, "\n"));

	[NoReturn]
	public void Fail(StringView message)
	{
		Error(message);
		Exit(1);
	}

	[NoReturn]
	public void Exit(int code)
	{
		mOut.Flush();
		exit((.)code);
	}

	[CLink, NoReturn]
	static extern void exit(int32 code);
	[CLink]
	static extern char8* strerror(int32 error);
	[CLink]
	static extern int32 open(char8* path, int32 flags, int32 mode);
	[CLink]
	static extern int read(int32 file, void* buffer, int size);
	[CLink]
	static extern int32 close(int32 file);
	[CLink]
	static extern int32* __errno_location();

	/// Reads a file, or standard input for a dash. The error is the text of the system.
	public Result<Span<uint8>, StringView> ReadFile(StringView path) => ReadFile(path, mText);

	public static Result<Span<uint8>, StringView> ReadFile(StringView path, TextArena arena)
	{
		const int32 cCloseOnExec = 0x80000;
		let isInput = path == "-";
		let file = isInput ? (int32)0 : open(scope String(path).CStr(), cCloseOnExec, 0);
		if (file < 0)
			return .Err(arena.Own(.(strerror(*__errno_location()))));
		defer { if (!isInput) close(file); }
		var data = scope List<uint8>();
		while (true)
		{
			data.Reserve(Math.Max(data.Count * 2, 1 << 16));
			let count = read(file, data.Ptr + data.Count, data.Capacity - data.Count);
			if (count < 0)
				return .Err(arena.Own(.(strerror(*__errno_location()))));
			if (count == 0)
				break;
			data.GrowUninitialized(count);
		}
		let bytes = arena.Bytes(data.Count);
		Internal.MemCpy(bytes.Ptr, data.Ptr, data.Count);
		return bytes;
	}
}
