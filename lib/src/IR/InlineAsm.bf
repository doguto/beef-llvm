// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/IR/InlineAsm.cpp
using System;
using System.Collections;

namespace BeefLLVM.IR;

/// One entry of the constraint string of inline assembly.
class AsmConstraint
{
	public enum Kind
	{
		Input,
		Output,
		Clobber,
		Label
	}

	public Kind mKind = .Input;
	/// The output must not share a register with an input.
	public bool mIsEarlyClobber;
	/// The operand is the address of the value.
	public bool mIsIndirect;
	public bool mIsCommutative;
	/// For every alternative the codes to choose from, for example "r", "{ax}" or "0".
	public List<List<String>> mAlternatives = new .() ~ { for (let codes in _) DeleteContainerAndItems!(codes); delete _; };
	/// For every alternative the number of the input that has to use the same register, or -1.
	public List<int> mMatchingInputs = new .() ~ delete _;
	public int mAlternative;

	public List<String> Codes => mAlternatives[mAlternative];
	public int MatchingInput => mMatchingInputs[mAlternative];
	/// The output whose register an input uses, or -1.
	public int MatchedOutput => (!Codes.IsEmpty && Codes[0][0].IsDigit) ? int.Parse(Codes[0]).Value : -1;

	static Result<AsmConstraint> ParseOne(StringView text, List<AsmConstraint> previous)
	{
		let result = new AsmConstraint();
		if (result.Parse(text, previous))
			return result;
		delete result;
		return .Err;
	}

	bool Parse(StringView text, List<AsmConstraint> previous)
	{
		var text;
		mAlternatives.Add(new .());
		mMatchingInputs.Add(-1);
		if (text.IsEmpty)
			return false;
		switch (text[0])
		{
		case '~': mKind = .Clobber;
		case '=': mKind = .Output;
		case '!': mKind = .Label;
		default:
		}
		if (mKind != .Input)
			text.RemoveFromStart(1);
		if (text.IsEmpty || ((mKind == .Clobber) && (text[0] != '{')))
			return false;
		if (text[0] == '*')
		{
			mIsIndirect = true;
			text.RemoveFromStart(1);
		}
		while (!text.IsEmpty && ((text[0] == '&') || (text[0] == '%') || (text[0] == '#') || (text[0] == '*')))
		{
			if (text[0] == '&')
			{
				if ((mKind != .Output) || mIsEarlyClobber)
					return false;
				mIsEarlyClobber = true;
			}
			else if (text[0] == '%')
			{
				if ((mKind == .Clobber) || mIsCommutative)
					return false;
				mIsCommutative = true;
			}
			else
				return false;
			text.RemoveFromStart(1);
		}
		if (text.IsEmpty)
			return false;

		while (!text.IsEmpty)
		{
			int length = 1, skipped = 0;
			let first = text[0];
			if (first == '|')
			{
				mAlternatives.Add(new .());
				mMatchingInputs.Add(-1);
				text.RemoveFromStart(1);
				continue;
			}
			if (first == '{')
			{
				let end = text.IndexOf('}');
				if (end < 0)
					return false;
				length = end + 1;
			}
			else if (first.IsDigit)
			{
				while ((length < text.Length) && text[length].IsDigit)
					length++;
				if (!(int.Parse(text.Substring(0, length)) case .Ok(let number)))
					return false;
				if ((number >= previous.Count) || (previous[number].mKind != .Output) || (mKind != .Input))
					return false;
				// An output cannot share its register with several inputs.
				let alternative = mAlternatives.Count - 1;
				let output = previous[number];
				if (alternative >= output.mAlternatives.Count)
					return false;
				let known = output.mMatchingInputs[alternative];
				if ((known != -1) && (known != previous.Count))
					return false;
				output.mMatchingInputs[alternative] = previous.Count;
			}
			else if (first == '^')
			{
				skipped = 1;
				length = 2;
			}
			else if (first == '@')
			{
				if ((text.Length < 2) || !text[1].IsDigit)
					return false;
				skipped = 2;
				length = text[1] - '0';
			}
			if ((length == 0) || (skipped + length > text.Length))
				return false;
			mAlternatives.Back.Add(new .(text.Substring(skipped, length)));
			text.RemoveFromStart(skipped + length);
		}
		return true;
	}

	/// Appends all constraints of a string. Fails if one is malformed.
	public static Result<void> ParseAll(StringView text, List<AsmConstraint> constraints)
	{
		if (text.IsEmpty)
			return .Ok;
		for (let part in text.Split(','))
		{
			if (!(ParseOne(part, constraints) case .Ok(let constraint)))
				return .Err;
			constraints.Add(constraint);
		}
		return .Ok;
	}
}
