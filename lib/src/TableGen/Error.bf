// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/TableGen/Error.cpp
using System;
using System.Collections;
using BeefLLVM.Support;

namespace BeefLLVM.TableGen;

/// Prints the diagnostics of one TableGen run. As in LLVM, a fatal error ends the process.
class Diagnostics
{
	public SourceMgr mSourceMgr = new .() ~ delete _;
	public int mErrorCount;

	void Print(Span<SMLoc> locs, SourceMgr.DiagKind kind, StringView message)
	{
		if (kind == .Error)
			mErrorCount++;
		let text = scope String();
		mSourceMgr.AppendMessage(text, locs.IsEmpty ? default : locs[0], kind, message);
		for (int i = 1; i < locs.Length; i++)
			mSourceMgr.AppendMessage(text, locs[i], .Note, "instantiated from multiclass");
		Console.Error.Write(text);
	}

	public void Note(StringView message)
	{
		Console.Error.Write(scope $"note: {message}\n");
	}

	public void Note(Span<SMLoc> locs, StringView message) => Print(locs, .Note, message);

	public void Warning(StringView message)
	{
		Console.Error.Write(scope $"warning: {message}\n");
	}

	public void Warning(Span<SMLoc> locs, StringView message) => Print(locs, .Warning, message);

	public void Warning(SMLoc loc, StringView message)
	{
		var loc;
		Print(.(&loc, 1), .Warning, message);
	}

	/// Upstream doesn't count errors without a location.
	public void Error(StringView message)
	{
		Console.Error.Write(scope $"error: {message}\n");
	}

	public void Error(SMLoc loc, StringView message)
	{
		var loc;
		Print(.(&loc, 1), .Error, message);
	}

	public void Error(Span<SMLoc> locs, StringView message) => Print(locs, .Error, message);

	[NoReturn]
	public void Fatal(StringView message)
	{
		Console.Error.Write(scope $"error: {message}\n");
		Exit();
	}

	[NoReturn]
	public void Fatal(Span<SMLoc> locs, StringView message)
	{
		Error(locs, message);
		Exit();
	}

	/// Ends the process with a note on an error that has been reported.
	[NoReturn]
	public void FatalNote(Span<SMLoc> locs, StringView message)
	{
		Note(locs, message);
		Exit();
	}

	/// Reports a fatal error at a record, which may be null.
	[NoReturn]
	public void Fatal(Record rec, StringView message)
	{
		if (rec != null)
			Error(rec.mLocs, message);
		else
			Console.Error.Write(scope $"error: {message}\n");
		Exit();
	}

	[NoReturn]
	public void Exit()
	{
		Console.Error.Flush();
		Environment.Exit(1);
	}

	/// Checks the condition of an assert statement. True if it does not hold.
	public bool CheckAssert(SMLoc loc, Init condition, Init message)
	{
		let value = condition.ConvertTo(condition.Records.mIntTy) as IntInit;
		if (value == null)
		{
			Error(loc, "assert condition must of type bit, bits, or int.");
			return true;
		}
		if (value.mValue != 0)
			return false;
		let text = message as StringInit;
		Error(loc, scope $"assertion failed: {(text != null) ? text.mValue : "(assert message is not a string)"}");
		return true;
	}

	/// Prints the message of a dump statement.
	public void Dump(SMLoc loc, Init message)
	{
		var loc;
		if (let text = message as StringInit)
			Note(.(&loc, 1), text.mValue);
		else
			Error(loc, "dump value is not of type string");
	}
}
