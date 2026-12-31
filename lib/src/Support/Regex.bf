// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Support/Regex.cpp and llvm/lib/Support/regcomp.c
//
// This is an altered version of the regular expression code by Henry Spencer, rewritten in Beef with another matcher.
// The notice of regcomp.c follows; see also licenses/COPYRIGHT.regex.
/*-
 * This code is derived from OpenBSD's libc/regex, original license follows:
 *
 * Copyright (c) 1992, 1993, 1994 Henry Spencer.
 * Copyright (c) 1992, 1993, 1994
 *	The Regents of the University of California.  All rights reserved.
 *
 * This code is derived from software contributed to Berkeley by
 * Henry Spencer.
 *
 * Redistribution and use in source and binary forms, with or without
 * modification, are permitted provided that the following conditions
 * are met:
 * 1. Redistributions of source code must retain the above copyright
 *    notice, this list of conditions and the following disclaimer.
 * 2. Redistributions in binary form must reproduce the above copyright
 *    notice, this list of conditions and the following disclaimer in the
 *    documentation and/or other materials provided with the distribution.
 * 3. Neither the name of the University nor the names of its contributors
 *    may be used to endorse or promote products derived from this software
 *    without specific prior written permission.
 *
 * THIS SOFTWARE IS PROVIDED BY THE REGENTS AND CONTRIBUTORS ``AS IS'' AND
 * ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE
 * IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE
 * ARE DISCLAIMED.  IN NO EVENT SHALL THE REGENTS OR CONTRIBUTORS BE LIABLE
 * FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL
 * DAMAGES (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS
 * OR SERVICES; LOSS OF USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION)
 * HOWEVER CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT
 * LIABILITY, OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY
 * OUT OF THE USE OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF
 * SUCH DAMAGE.
 *
 *	@(#)regcomp.c	8.5 (Berkeley) 3/20/94
 */
using System;
using System.Collections;

namespace BeefLLVM.Support;

/// A POSIX extended regular expression, matched by simulating an NFA.
/// Back-references and the word boundaries [[:<:]] and [[:>:]] are reported as errors.
class Regex
{
	enum Op : uint8
	{
		Set,
		LineStart,
		LineEnd,
		Split,
		Jump,
		Match
	}

	struct Inst
	{
		public Op mOp;
		/// The index in mSets, or a jump target.
		public int32 mX;
		public int32 mY;
	}

	/// The bytes that one step accepts.
	struct ByteSet
	{
		public uint64[4] mBits;

		public bool Has(uint8 c) => (mBits[c >> 6] >> (c & 63)) & 1 != 0;
		public void Add(uint8 c) mut => mBits[c >> 6] |= 1UL << (c & 63);
		public void Invert() mut
		{
			for (int i < 4)
				mBits[i] = ~mBits[i];
		}
	}

	const int cMaxRepeat = 255;

	String mPattern = new .() ~ delete _;
	List<Inst> mCode = new .() ~ delete _;
	List<ByteSet> mSets = new .() ~ delete _;
	String mError ~ delete _;
	int mPos;

	public bool IsValid => mError == null;
	public StringView Error => mError;

	readonly bool mIgnoresCase;

	public this(StringView pattern, bool ignoresCase = false)
	{
		mIgnoresCase = ignoresCase;
		mPattern.Set(pattern);
		ParseAlternatives('\0');
		Emit(.Match);
	}

	void Fail(StringView message)
	{
		if (mError == null)
			mError = new .(message);
		mPos = mPattern.Length;
	}

	bool More => mPos < mPattern.Length;
	char8 Peek => More ? mPattern[mPos] : '\0';

	int32 Emit(Op op, int x = 0, int y = 0)
	{
		mCode.Add(.() { mOp = op, mX = (.)x, mY = (.)y });
		return (.)(mCode.Count - 1);
	}

	void EmitSet(ByteSet set)
	{
		mSets.Add(set);
		Emit(.Set, mSets.Count - 1);
	}

	/// Moves the code from start on by one instruction and puts a new one in front.
	void Insert(int start, Op op, int x, int y)
	{
		let inserted = Inst() { mOp = op, mX = (.)x, mY = (.)y };
		mCode.Insert(start, inserted);
		for (int i = start + 1; i < mCode.Count; i++)
		{
			ref Inst inst = ref mCode[i];
			if ((inst.mOp != .Split) && (inst.mOp != .Jump))
				continue;
			if (inst.mX >= start)
				inst.mX++;
			if (inst.mY >= start)
				inst.mY++;
		}
	}

	void ParseAlternatives(char8 stop)
	{
		let exits = scope List<int32>();
		while (true)
		{
			let start = mCode.Count;
			let pos = mPos;
			while (More && (Peek != '|') && !((stop != '\0') && (Peek == stop)))
				ParseRepeated();
			if (mPos == pos)
			{
				Fail("empty (sub)expression");
				return;
			}
			if (Peek != '|')
				break;
			mPos++;
			Insert(start, .Split, start + 1, mCode.Count + 2);
			exits.Add(Emit(.Jump));
		}
		for (let exit in exits)
			mCode[exit].mX = (.)mCode.Count;
	}

	bool AtRepeat()
	{
		let c = Peek;
		return (c == '*') || (c == '+') || (c == '?')
			|| ((c == '{') && (mPos + 1 < mPattern.Length) && mPattern[mPos + 1].IsDigit);
	}

	int ParseCount()
	{
		int count = 0;
		let start = mPos;
		while (More && Peek.IsDigit && (count <= cMaxRepeat))
			count = count * 10 + (mPattern[mPos++] - '0');
		if ((start == mPos) || (count > cMaxRepeat))
			Fail("invalid repetition count(s)");
		return count;
	}

	void ParseRepeated()
	{
		let start = mCode.Count;
		let isCaret = Peek == '^';
		ParseAtom();
		if (!More || !AtRepeat())
			return;
		if (isCaret)
		{
			Fail("repetition-operator operand invalid");
			return;
		}
		switch (mPattern[mPos++])
		{
		case '*':
			Insert(start, .Split, start + 1, mCode.Count + 2);
			Emit(.Jump, start);
		case '+':
			Emit(.Split, start, mCode.Count + 1);
		case '?':
			Insert(start, .Split, start + 1, mCode.Count + 1);
		default:
			let least = ParseCount();
			var most = least;
			if (Peek == ',')
			{
				mPos++;
				most = Peek.IsDigit ? ParseCount() : -1;
				if ((most >= 0) && (least > most))
					Fail("invalid repetition count(s)");
			}
			if (Peek != '}')
				Fail(mPattern.IndexOf('}', mPos) < 0 ? "braces not balanced" : "invalid repetition count(s)");
			mPos++;
			Repeat(start, least, most);
		}
		if (More && AtRepeat())
			Fail("repetition-operator operand invalid");
	}

	/// Replaces the code from start on with least to most copies of itself; most is -1 for no limit.
	void Repeat(int start, int least, int most)
	{
		if (!IsValid)
			return;
		let body = scope List<Inst>();
		for (int i = start; i < mCode.Count; i++)
			body.Add(mCode[i]);
		mCode.RemoveRange(start, mCode.Count - start);
		void Copy()
		{
			let offset = mCode.Count - start;
			for (var inst in body)
			{
				if ((inst.mOp == .Split) || (inst.mOp == .Jump))
				{
					inst.mX += (.)offset;
					inst.mY += (.)offset;
				}
				mCode.Add(inst);
			}
		}
		for (int i < least)
			Copy();
		if (most < 0)
		{
			let split = Emit(.Split);
			Copy();
			Emit(.Jump, split);
			mCode[split].mX = split + 1;
			mCode[split].mY = (.)mCode.Count;
			return;
		}
		let splits = scope List<int32>();
		for (int i = least; i < most; i++)
		{
			splits.Add(Emit(.Split));
			Copy();
		}
		for (let split in splits)
		{
			mCode[split].mX = split + 1;
			mCode[split].mY = (.)mCode.Count;
		}
	}

	void ParseAtom()
	{
		var c = mPattern[mPos++];
		switch (c)
		{
		case '(':
			if (!More)
			{
				Fail("parentheses not balanced");
				return;
			}
			if (Peek != ')')
				ParseAlternatives(')');
			if (Peek != ')')
				Fail("parentheses not balanced");
			mPos++;
			return;
		case ')':
			Fail("parentheses not balanced");
			return;
		case '^':
			Emit(.LineStart);
			return;
		case '$':
			Emit(.LineEnd);
			return;
		case '*', '+', '?':
			Fail("repetition-operator operand invalid");
			return;
		case '.':
			ByteSet any = default;
			any.Invert();
			EmitSet(any);
			return;
		case '[':
			ParseBracket();
			return;
		case '\\':
			if (!More)
			{
				Fail("trailing backslash (\\)");
				return;
			}
			c = mPattern[mPos++];
			if ((c >= '1') && (c <= '9'))
			{
				Fail("back-references are not supported");
				return;
			}
		case '{':
			if (More && Peek.IsDigit)
			{
				Fail("repetition-operator operand invalid");
				return;
			}
		default:
		}
		ByteSet set = default;
		set.Add((.)c);
		AddOtherCase(ref set);
		EmitSet(set);
	}

	void AddOtherCase(ref ByteSet set)
	{
		if (!mIgnoresCase)
			return;
		for (uint8 c = (.)'A'; c <= (.)'Z'; c++)
		{
			if (set.Has(c) || set.Has(c + 32))
			{
				set.Add(c);
				set.Add(c + 32);
			}
		}
	}

	bool Eat(StringView text)
	{
		if (!StringView(mPattern, Math.Min(mPos, mPattern.Length)).StartsWith(text))
			return false;
		mPos += text.Length;
		return true;
	}

	void ParseBracket()
	{
		let rest = StringView(mPattern, mPos);
		if (rest.StartsWith("[:<:]]") || rest.StartsWith("[:>:]]"))
		{
			Fail("word boundaries are not supported");
			return;
		}
		ByteSet set = default;
		let invert = Eat("^");
		if (Eat("]"))
			set.Add((.)']');
		else if (Eat("-"))
			set.Add((.)'-');
		while (More && (Peek != ']') && !StringView(mPattern, mPos).StartsWith("-]"))
			ParseBracketTerm(ref set);
		if (Eat("-"))
			set.Add((.)'-');
		if (!Eat("]"))
		{
			Fail("brackets ([ ]) not balanced");
			return;
		}
		AddOtherCase(ref set);
		if (invert)
			set.Invert();
		EmitSet(set);
	}

	void ParseBracketTerm(ref ByteSet set)
	{
		if (Eat("[:"))
		{
			let end = mPattern.IndexOf(":]", mPos);
			if (end < 0)
			{
				Fail("brackets ([ ]) not balanced");
				return;
			}
			let name = StringView(mPattern, mPos, end - mPos);
			mPos = end + 2;
			for (int i < 128)
			{
				let c = (char8)i;
				bool has;
				switch (name)
				{
				case "alnum": has = c.IsLetterOrDigit;
				case "alpha": has = c.IsLetter;
				case "blank": has = (c == ' ') || (c == '\t');
				case "cntrl": has = (i < 32) || (i == 127);
				case "digit": has = c.IsDigit;
				case "graph": has = (i > 32) && (i < 127);
				case "lower": has = c.IsLower;
				case "print": has = (i >= 32) && (i < 127);
				case "punct": has = (i > 32) && (i < 127) && !c.IsLetterOrDigit;
				case "space": has = (c == ' ') || ((i >= 9) && (i <= 13));
				case "upper": has = c.IsUpper;
				case "xdigit": has = (uint32)StringExtras.DigitValue(c) < 16;
				default:
					Fail("invalid character class");
					return;
				}
				if (has)
					set.Add((.)i);
			}
			return;
		}
		if (Peek == '-')
		{
			Fail("invalid character range");
			return;
		}
		if (StringView(mPattern, mPos).StartsWith("[=") || StringView(mPattern, mPos).StartsWith("[."))
		{
			Fail("collating elements are not supported");
			return;
		}
		let first = (uint8)mPattern[mPos++];
		var last = first;
		if ((Peek == '-') && (mPos + 1 < mPattern.Length) && (mPattern[mPos + 1] != ']'))
		{
			mPos++;
			last = (uint8)mPattern[mPos++];
		}
		if (first > last)
			Fail("invalid character range");
		for (int c = first; c <= last; c++)
			set.Add((.)c);
	}

	/// Whether the expression matches anywhere in text.
	public bool Match(StringView text)
	{
		Runtime.Assert(IsValid);
		let marks = scope int[mCode.Count];
		let stack = scope List<int32>();
		var current = scope List<int32>();
		var next = scope List<int32>();
		/// Adds the states reachable from pc without reading; true if the match is complete.
		bool Follow(List<int32> states, int32 pc, int pos)
		{
			stack.Add(pc);
			while (stack.Count > 0)
			{
				let at = stack.PopBack();
				if (marks[at] == pos + 1)
					continue;
				marks[at] = pos + 1;
				let inst = mCode[at];
				switch (inst.mOp)
				{
				case .Match:
					return true;
				case .Set:
					states.Add(at);
				case .Jump:
					stack.Add(inst.mX);
				case .Split:
					stack.Add(inst.mY);
					stack.Add(inst.mX);
				case .LineStart:
					if (pos == 0)
						stack.Add(at + 1);
				case .LineEnd:
					if (pos == text.Length)
						stack.Add(at + 1);
				}
			}
			return false;
		}
		for (int pos = 0; true; pos++)
		{
			if (Follow(current, 0, pos))
				return true;
			if (pos == text.Length)
				return false;
			next.Clear();
			for (let at in current)
			{
				if (mSets[mCode[at].mX].Has((.)text[pos]) && Follow(next, at + 1, pos + 1))
					return true;
			}
			Swap!(current, next);
		}
	}
}
