// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the parts of llvm/lib/Support/YAMLParser.cpp that machine IR needs
using System;
using System.Collections;

namespace BeefLLVM.Support;

/// A value in a YAML document.
class YamlNode
{
	public enum Kind : uint8
	{
		Null, Scalar, BlockScalar, Sequence, Mapping
	}

	public Kind mKind;
	/// The range in the source.
	public int mPos;
	public int mEnd;
	/// Of scalars, without quotes and escapes. Points into mBuffer or the source.
	public StringView mText;
	public String mBuffer ~ delete _;
	/// Elements of a sequence, or the values of a mapping.
	public List<YamlNode> mItems ~ if (_ != null) { DeleteContainerAndItems!(_); }
	/// For each value of a mapping its key.
	public List<YamlNode> mKeys ~ if (_ != null) { DeleteContainerAndItems!(_); }

	public this(Kind kind, int pos)
	{
		mKind = kind;
		mPos = mEnd = pos;
	}

	public bool IsScalar => (mKind == .Scalar) || (mKind == .BlockScalar);

	/// The value of a key, null if there is none.
	public YamlNode Find(StringView key)
	{
		for (int i < mKeys.Count)
		{
			if (mKeys[i].mText == key)
				return mItems[i];
		}
		return null;
	}
}

/// Splits a stream into documents. Anchors, aliases, tags and complex keys are errors.
class YamlParser
{
	StringView mSource;
	int mPos;
	int mLineStart;
	int mFlowDepth;
	public String mError = new .() ~ delete _;
	public int mErrorPos;

	public this(StringView source)
	{
		mSource = source;
		if (mSource.StartsWith("\u{FEFF}"))
			mPos = 3;
	}

	public bool Failed => !mError.IsEmpty;

	void Fail(int pos, StringView message)
	{
		if (Failed)
			return;
		mError.Set(message);
		mErrorPos = pos;
		mPos = mSource.Length;
	}

	char8 At(int pos) => (pos < mSource.Length) ? mSource[pos] : '\0';
	bool IsBlankAt(int pos) => (pos >= mSource.Length) || (mSource[pos] == ' ') || (mSource[pos] == '\t') || (mSource[pos] == '\n') || (mSource[pos] == '\r');
	int Column => mPos - mLineStart;
	bool AtMarker(StringView marker) => (Column == 0) && mSource.Substring(Math.Min(mPos, mSource.Length)).StartsWith(marker) && IsBlankAt(mPos + 3);
	bool AtDocumentEnd => (mPos >= mSource.Length) || AtMarker("---") || AtMarker("...");

	/// Moves to the next text that is not a comment.
	void SkipBlanks()
	{
		while (mPos < mSource.Length)
		{
			let c = mSource[mPos];
			if (c == '\n')
			{
				mPos++;
				mLineStart = mPos;
			}
			else if ((c == ' ') || (c == '\t') || (c == '\r'))
				mPos++;
			else if ((c == '#') && ((mPos == 0) || IsBlankAt(mPos - 1)))
			{
				while ((mPos < mSource.Length) && (mSource[mPos] != '\n'))
					mPos++;
			}
			else
				break;
		}
	}

	/// The next document, null at the end of the stream or after an error.
	public YamlNode NextDocument()
	{
		while (true)
		{
			SkipBlanks();
			while (AtMarker("..."))
			{
				mPos += 3;
				SkipBlanks();
			}
			if (Failed || (mPos >= mSource.Length))
				return null;
			if (AtMarker("---"))
				mPos += 3;
			let node = ParseNode(-1);
			SkipBlanks();
			if (!AtDocumentEnd)
				Fail(mPos, "unexpected token");
			if (!Failed && (node.mKind != .Null))
				return node;
			delete node;
			if (Failed)
				return null;
		}
	}

	/// A value whose lines are indented by more than indent. A sequence that is the value of a key may start in the key's column.
	YamlNode ParseNode(int indent, bool isMapValue = false)
	{
		SkipBlanks();
		let start = mPos;
		if (AtDocumentEnd)
			return new .(.Null, start);
		let c = mSource[mPos];
		let isSequence = (c == '-') && IsBlankAt(mPos + 1);
		if (mFlowDepth == 0)
		{
			if ((Column < indent) || ((Column == indent) && !(isSequence && isMapValue)))
				return new .(.Null, start);
			if ((c == '|') || (c == '>'))
				return ParseBlockScalar(indent);
		}
		// Accepted inside braces as well.
		if (isSequence)
			return ParseBlockSequence();
		if (c == '[')
			return ParseFlowSequence();
		if (c == '{')
			return ParseFlowMapping();
		let column = Column;
		let scalar = ParseScalar(indent);
		if ((mFlowDepth == 0) && AtKeyEnd)
			return ParseBlockMapping(scalar, column);
		return scalar;
	}

	bool AtKeyEnd => (At(mPos) == ':') && (IsBlankAt(mPos + 1) || ((mFlowDepth > 0) && (",[]{}".Contains(At(mPos + 1)))));

	YamlNode ParseBlockSequence()
	{
		let node = new YamlNode(.Sequence, mPos);
		node.mItems = new .();
		let column = Column;
		while (!AtDocumentEnd && (Column == column) && (mSource[mPos] == '-') && IsBlankAt(mPos + 1))
		{
			mPos++;
			node.mItems.Add(ParseNode(column));
			node.mEnd = mPos;
			SkipBlanks();
		}
		if ((mFlowDepth == 0) && !AtDocumentEnd && (Column > column))
			Fail(mPos, "unexpected token");
		return node;
	}

	YamlNode ParseBlockMapping(YamlNode firstKey, int column)
	{
		let node = new YamlNode(.Mapping, firstKey.mPos);
		node.mItems = new .();
		node.mKeys = new .();
		var key = firstKey;
		while (true)
		{
			AddKey(node, key);
			mPos++;
			node.mItems.Add(ParseNode(column, true));
			node.mEnd = mPos;
			SkipBlanks();
			if (AtDocumentEnd || (Column < column))
				return node;
			if (Column > column)
			{
				Fail(mPos, "unexpected token");
				return node;
			}
			let start = mPos;
			key = ParseScalar(column);
			if (!AtKeyEnd)
			{
				delete key;
				Fail(start, "could not find expected ':'");
				return node;
			}
		}
	}

	void AddKey(YamlNode node, YamlNode key)
	{
		if (node.Find(key.mText) != null)
			Fail(key.mPos, scope $"duplicated mapping key '{key.mText}'");
		node.mKeys.Add(key);
	}

	YamlNode ParseFlowSequence()
	{
		let node = new YamlNode(.Sequence, mPos);
		node.mItems = new .();
		mFlowDepth++;
		mPos++;
		while (true)
		{
			SkipBlanks();
			if (At(mPos) == ']')
				break;
			node.mItems.Add(ParseNode(0));
			SkipBlanks();
			if (At(mPos) == ',')
				mPos++;
			else if (At(mPos) != ']')
			{
				Fail(mPos, "expected , or ] in flow sequence");
				break;
			}
		}
		mPos++;
		mFlowDepth--;
		node.mEnd = mPos;
		return node;
	}

	YamlNode ParseFlowMapping()
	{
		let node = new YamlNode(.Mapping, mPos);
		node.mItems = new .();
		node.mKeys = new .();
		mFlowDepth++;
		mPos++;
		while (true)
		{
			SkipBlanks();
			if (At(mPos) == '}')
				break;
			if (mPos >= mSource.Length)
			{
				Fail(mPos, "expected , or } in flow mapping");
				break;
			}
			AddKey(node, ParseScalar(0));
			SkipBlanks();
			if (At(mPos) == ':')
			{
				mPos++;
				SkipBlanks();
				let isEmpty = (At(mPos) == ',') || (At(mPos) == '}');
				node.mItems.Add(isEmpty ? new YamlNode(.Null, mPos) : ParseNode(0));
				SkipBlanks();
			}
			else
				node.mItems.Add(new YamlNode(.Null, mPos));
			if (At(mPos) == ',')
				mPos++;
			else if (At(mPos) != '}')
			{
				Fail(mPos, "expected , or } in flow mapping");
				break;
			}
		}
		mPos++;
		mFlowDepth--;
		node.mEnd = mPos;
		return node;
	}

	/// Never leaves the line in front of the ':' of a key.
	YamlNode ParseScalar(int indent)
	{
		let node = new YamlNode(.Scalar, mPos);
		let c = At(mPos);
		if (c == '\'')
			ParseSingleQuoted(node);
		else if (c == '"')
			ParseDoubleQuoted(node);
		else if ((c == '&') || (c == '*') || (c == '!') || (c == '?') && IsBlankAt(mPos + 1))
			Fail(mPos, scope $"YAML '{c}' is not supported yet");
		else if ("-?:,[]{}#&*!|>'\"%@`".Contains(c) && !(((c == '-') || (c == '?') || (c == ':')) && !IsBlankAt(mPos + 1)))
			Fail(mPos, "unrecognized character while tokenizing");
		else
			ParsePlain(node, indent);
		node.mEnd = mPos;
		return node;
	}

	void ParsePlain(YamlNode node, int indent)
	{
		int LineEnd()
		{
			while (mPos < mSource.Length)
			{
				let c = mSource[mPos];
				if ((c == '\n') || (c == '\r') || AtKeyEnd || ((c == '#') && IsBlankAt(mPos - 1)) || ((mFlowDepth > 0) && ",[]{}".Contains(c)))
					break;
				mPos++;
			}
			var end = mPos;
			while ((mSource[end - 1] == ' ') || (mSource[end - 1] == '\t'))
				end--;
			return end;
		}
		let start = mPos;
		var end = LineEnd();
		node.mText = mSource.Substring(start, end - start);
		// Lines that belong to the same text are joined.
		while ((At(mPos) == '\n') || (At(mPos) == '\r'))
		{
			let savedPos = mPos;
			let savedLine = mLineStart;
			SkipBlanks();
			let lineStart = mPos;
			if (AtDocumentEnd || ((mFlowDepth == 0) && (Column <= indent)) || ((mFlowDepth > 0) && ",[]{}".Contains(At(mPos))))
			{
				mPos = savedPos;
				mLineStart = savedLine;
				break;
			}
			end = LineEnd();
			if (AtKeyEnd)
			{
				Fail(lineStart, "unexpected token");
				return;
			}
			if (node.mBuffer == null)
				node.mBuffer = new .(node.mText);
			node.mBuffer.Append(' ');
			node.mBuffer.Append(mSource.Substring(lineStart, end - lineStart));
			node.mText = node.mBuffer;
		}
		if (node.mBuffer == null)
			mPos = end;
		while ((At(mPos) == ' ') || (At(mPos) == '\t'))
			mPos++;
	}

	/// A line break inside quotes stands for a space.
	void FoldLine(String buffer)
	{
		while (buffer.EndsWith(' ') || buffer.EndsWith('\t'))
			buffer.RemoveFromEnd(1);
		buffer.Append(' ');
		mLineStart = mPos + 1;
		while (IsBlankAt(mPos) && (mPos < mSource.Length))
		{
			if (mSource[mPos] == '\n')
				mLineStart = mPos + 1;
			mPos++;
		}
	}

	void ParseSingleQuoted(YamlNode node)
	{
		let start = ++mPos;
		while (true)
		{
			if (mPos >= mSource.Length)
			{
				Fail(node.mPos, "Expected quote at end of scalar");
				return;
			}
			let c = mSource[mPos];
			if ((c == '\'') && (At(mPos + 1) != '\''))
				break;
			if ((node.mBuffer == null) && ((c == '\'') || (c == '\n')))
				node.mBuffer = new .(mSource.Substring(start, mPos - start));
			if (c == '\n')
			{
				FoldLine(node.mBuffer);
				continue;
			}
			if (node.mBuffer != null)
				node.mBuffer.Append(c);
			mPos += (c == '\'') ? 2 : 1;
		}
		node.mText = (node.mBuffer != null) ? node.mBuffer : mSource.Substring(start, mPos - start);
		mPos++;
	}

	void ParseDoubleQuoted(YamlNode node)
	{
		mPos++;
		let buffer = node.mBuffer = new .();
		while (true)
		{
			if (mPos >= mSource.Length)
			{
				Fail(node.mPos, "Expected quote at end of scalar");
				return;
			}
			let c = mSource[mPos];
			if (c == '"')
				break;
			if (c == '\n')
			{
				FoldLine(buffer);
				continue;
			}
			mPos++;
			if (c != '\\')
			{
				buffer.Append(c);
				continue;
			}
			let escape = At(mPos++);
			int digits = 0;
			switch (escape)
			{
			case '0': buffer.Append('\0');
			case 'a': buffer.Append('\a');
			case 'b': buffer.Append('\b');
			case 't', '\t': buffer.Append('\t');
			case 'n': buffer.Append('\n');
			case 'v': buffer.Append('\v');
			case 'f': buffer.Append('\f');
			case 'r': buffer.Append('\r');
			case 'e': buffer.Append((char8)0x1B);
			case ' ', '"', '/', '\\': buffer.Append(escape);
			case 'N': buffer.Append((char32)0x85);
			case '_': buffer.Append((char32)0xA0);
			case 'L': buffer.Append((char32)0x2028);
			case 'P': buffer.Append((char32)0x2029);
			case 'x': digits = 2;
			case 'u': digits = 4;
			case 'U': digits = 8;
			case '\n':
				mLineStart = mPos;
				while ((At(mPos) == ' ') || (At(mPos) == '\t'))
					mPos++;
			default:
				Fail(mPos - 1, "Unrecognized escape code");
				return;
			}
			if (digits != 0)
			{
				uint32 code = 0;
				for (int i < digits)
				{
					let digit = At(mPos++);
					if (!digit.IsNumber && !((digit.ToLower >= 'a') && (digit.ToLower <= 'f')))
					{
						Fail(mPos - 1, "Unrecognized escape code");
						return;
					}
					code = code * 16 + (digit.IsNumber ? (uint32)(digit - '0') : (uint32)(digit.ToLower - 'a') + 10);
				}
				buffer.Append((char32)code);
			}
		}
		node.mText = buffer;
		mPos++;
	}

	YamlNode ParseBlockScalar(int parentIndent)
	{
		let node = new YamlNode(.BlockScalar, mPos);
		let isFolded = mSource[mPos] == '>';
		mPos++;
		char8 chomp = 0;
		int indent = 0;
		while (!IsBlankAt(mPos))
		{
			let c = mSource[mPos++];
			if ((c == '+') || (c == '-'))
				chomp = c;
			else if (c.IsNumber && (c != '0'))
				indent = Math.Max(parentIndent, 0) + (c - '0');
			else
			{
				Fail(mPos - 1, "Expected a line break after block scalar header");
				return node;
			}
		}
		// Rest of the line may only be a comment.
		while ((At(mPos) == ' ') || (At(mPos) == '\t'))
			mPos++;
		if (At(mPos) == '#')
		{
			while ((mPos < mSource.Length) && (mSource[mPos] != '\n'))
				mPos++;
		}
		if (At(mPos) == '\r')
			mPos++;
		if ((mPos < mSource.Length) && (mSource[mPos] != '\n'))
		{
			Fail(mPos, "Expected a line break after block scalar header");
			return node;
		}
		mPos = Math.Min(mPos + 1, mSource.Length);
		mLineStart = mPos;
		node.mPos = mPos;
		if (isFolded)
		{
			Fail(node.mPos, "folded YAML block scalars are not supported yet");
			return node;
		}
		let buffer = node.mBuffer = new .();
		int breaks = 0;
		while (mPos < mSource.Length)
		{
			var lineEnd = mSource.IndexOf('\n', mPos);
			if (lineEnd < 0)
				lineEnd = mSource.Length;
			var text = mPos;
			while ((text < lineEnd) && (mSource[text] == ' ') && ((indent == 0) || (text - mPos < indent)))
				text++;
			let isBlank = (text == lineEnd) || ((mSource[text] == '\r') && (text + 1 == lineEnd));
			if (!isBlank)
			{
				if (indent == 0)
					indent = text - mPos;
				if ((text - mPos < indent) || (indent <= parentIndent) || AtMarker("---") || AtMarker("..."))
					break;
				buffer.Append('\n', breaks);
				breaks = 0;
				buffer.Append(mSource.Substring(text, lineEnd - text - ((mSource[lineEnd - 1] == '\r') ? 1 : 0)));
			}
			breaks++;
			mPos = Math.Min(lineEnd + 1, mSource.Length);
			mLineStart = mPos;
		}
		if (chomp == '+')
			buffer.Append('\n', breaks);
		else if ((chomp == 0) && !buffer.IsEmpty)
			buffer.Append('\n');
		node.mText = buffer;
		node.mEnd = mPos;
		return node;
	}
}
