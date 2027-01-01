// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the parts of llvm/lib/Support/YAMLTraits.cpp that machine IR needs
using System;
using System.Collections;

namespace BeefLLVM.Support;

/// A text with its place in the source. The memory belongs to someone else.
struct YamlText
{
	public StringView mText;
	public int mPos = -1;
	public int mEnd = -1;

	public this(StringView text = "")
	{
		mText = text;
	}

	public static implicit operator Self(StringView text) => .(text);
	public bool IsEmpty => mText.IsEmpty;
	public int Length => mText.Length;
}

/// What is written as a mapping. The same function describes reading and writing.
interface IYamlMapping
{
	void Map(YamlIO io) mut;
	/// Whether it stands on one line.
	bool IsFlow { get; }
}

/// Reads or writes values key by key, so that one description of the format is enough for both.
class YamlIO
{
	enum State : uint8
	{
		SeqFirst, SeqOther, FlowSeqFirst, FlowSeqOther, MapFirst, MapOther, FlowMapFirst, FlowMapOther
	}

	/// Lists and mappings on one line go on in the next one behind this column.
	public int mWrapColumn = 70;

	// Reading

	YamlNode mCurrent;
	List<YamlNode> mSaved = new .() ~ delete _;
	/// The keys that the reader asked for, for each open mapping.
	List<List<StringView>> mKnownKeys = new .() ~ DeleteContainerAndItems!(_);
	public String mError = new .() ~ delete _;
	public int mErrorPos;

	// Writing

	String mOut;
	/// Whether to write values that are the default.
	bool mWriteDefaults;
	List<State> mStates = new .() ~ delete _;
	StringView mPadding;
	StringView mPaddingBeforeContainer;
	int mColumn;
	int mFlowStart;
	int mMapFlowStart;

	/// Reads from a node.
	public this(YamlNode node)
	{
		mCurrent = node;
	}

	/// Appends to out.
	public this(String out_, bool writeDefaults)
	{
		mOut = out_;
		mWriteDefaults = writeDefaults;
	}

	public bool IsOutput => mOut != null;
	public bool Failed => !mError.IsEmpty;

	void Fail(YamlNode node, StringView message)
	{
		if (Failed)
			return;
		mError.Set(message);
		mErrorPos = node.mPos;
	}

	// Mappings

	public void Document<T>(ref T value) where T : IYamlMapping
	{
		if (IsOutput)
		{
			EndLine("---");
			Mapping(ref value);
			Write("\n...\n");
		}
		else
			Mapping(ref value);
	}

	/// Writes a document that is a single long text.
	public static void WriteBlockDocument(StringView text, String out_)
	{
		let io = scope YamlIO(out_, true);
		io.EndLine("---");
		io.WriteBlock(text);
		io.Write("\n...\n");
	}

	public void Mapping<T>(ref T value) where T : IYamlMapping
	{
		let isFlow = value.IsFlow;
		if (IsOutput)
		{
			if (isFlow)
			{
				mStates.Add(.FlowMapFirst);
				NewLineCheck();
				mMapFlowStart = mColumn;
				Write("{ ");
				value.Map(this);
				mStates.PopBack();
				EndLine(" }");
				return;
			}
			BeginContainer(.MapFirst);
			value.Map(this);
			EndContainer(.MapFirst, "{}", false);
			return;
		}
		mKnownKeys.Add(new .());
		value.Map(this);
		let known = mKnownKeys.PopBack();
		defer delete known;
		if (Failed || (mCurrent.mKind != .Mapping))
			return;
		for (let key in mCurrent.mKeys)
		{
			if (!known.Contains(key.mText))
			{
				Fail(key, scope $"unknown key '{key.mText}'");
				return;
			}
		}
	}

	/// Starts the value of a key. If there is nothing to read or write, returns false; the value is then the default.
	public bool BeginKey(StringView key, bool isRequired, bool isDefault)
	{
		if (IsOutput)
		{
			if (!isRequired && isDefault && !mWriteDefaults)
				return false;
			if ((mStates.Back == .FlowMapFirst) || (mStates.Back == .FlowMapOther))
			{
				if (mStates.Back == .FlowMapOther)
					Write(", ");
				Wrap(mMapFlowStart);
				Write(key);
				Write(": ");
				return true;
			}
			NewLineCheck();
			Write(key);
			Write(":");
			const String cSpaces = "                ";
			mPadding = (key.Length < cSpaces.Length) ? StringView(cSpaces, key.Length) : " ";
			return true;
		}
		if (Failed)
			return false;
		if (mCurrent.mKind != .Mapping)
		{
			if (isRequired || (mCurrent.mKind != .Null))
				Fail(mCurrent, "not a mapping");
			return false;
		}
		mKnownKeys.Back.Add(key);
		let value = mCurrent.Find(key);
		if (value == null)
		{
			if (isRequired)
				Fail(mCurrent, scope $"missing required key '{key}'");
			return false;
		}
		mSaved.Add(mCurrent);
		mCurrent = value;
		return true;
	}

	/// Whether the text has the key. Only for reading.
	public bool HasKey(StringView key) => !IsOutput && (mCurrent.mKind == .Mapping) && (mCurrent.Find(key) != null);

	/// Reports an error if the text does not have the key.
	public void Require(StringView key)
	{
		if (!IsOutput && !Failed && !HasKey(key))
			Fail(mCurrent, scope $"missing required key '{key}'");
	}

	public void EndKey()
	{
		if (!IsOutput)
			mCurrent = mSaved.PopBack();
		else if (mStates.Back == .MapFirst)
			mStates.Back = .MapOther;
		else if (mStates.Back == .FlowMapFirst)
			mStates.Back = .FlowMapOther;
	}

	/// A mapping as the value of a key. isDefault matters only for writing.
	public void Map<T>(StringView key, ref T value, bool isDefault = false) where T : IYamlMapping
	{
		if (!BeginKey(key, false, isDefault))
			return;
		Mapping(ref value);
		EndKey();
	}

	// Sequences

	/// The number of elements to read.
	int CountElements()
	{
		if (mCurrent.mKind == .Sequence)
			return mCurrent.mItems.Count;
		if ((mCurrent.mKind != .Null) && !(mCurrent.IsScalar && IsNull(mCurrent.mText)))
			Fail(mCurrent, "not a sequence");
		return 0;
	}

	void BeginElement(int index)
	{
		if (IsOutput)
			return;
		mSaved.Add(mCurrent);
		mCurrent = mCurrent.mItems[index];
	}

	void EndElement()
	{
		if (!IsOutput)
			mCurrent = mSaved.PopBack();
		else if (mStates.Back == .SeqFirst)
			mStates.Back = .SeqOther;
	}

	/// A list of mappings. Without a default an empty list is never written.
	public void List<T>(StringView key, List<T> list, bool hasDefault = true) where T : IYamlMapping, struct, new
	{
		if (IsOutput && !hasDefault && list.IsEmpty)
			return;
		if (!BeginKey(key, false, list.IsEmpty))
			return;
		if (IsOutput)
			BeginContainer(.SeqFirst);
		let count = IsOutput ? list.Count : CountElements();
		for (int i < count)
		{
			if (Failed)
				break;
			BeginElement(i);
			if (!IsOutput)
				list.Add(T());
			Mapping(ref list[i]);
			EndElement();
		}
		if (IsOutput)
			EndContainer(.SeqFirst, "[]", true);
		EndKey();
	}

	/// A list of texts, on one line if it is a flow sequence.
	public void Texts(StringView key, List<YamlText> list, bool isFlow, bool isDefault)
	{
		if (!BeginKey(key, false, isDefault))
			return;
		if (IsOutput && isFlow)
		{
			BeginFlowSequence();
			for (let text in list)
			{
				if (@text.Index > 0)
					Write(", ");
				Wrap(mFlowStart);
				WriteScalar(text.mText, true);
			}
			EndFlowSequence();
		}
		else
		{
			if (IsOutput)
				BeginContainer(.SeqFirst);
			let count = IsOutput ? list.Count : CountElements();
			for (int i < count)
			{
				BeginElement(i);
				if (IsOutput)
					WriteScalar(list[i].mText, true);
				else
				{
					YamlText text = .();
					ReadText(ref text);
					list.Add(text);
				}
				EndElement();
			}
			if (IsOutput)
				EndContainer(.SeqFirst, "[]", true);
		}
		EndKey();
	}

	/// A flow sequence of numbers, which is not written if it is empty.
	public void Numbers(StringView key, List<uint64> list)
	{
		if ((IsOutput && list.IsEmpty) || !BeginKey(key, false, false))
			return;
		if (IsOutput)
		{
			BeginFlowSequence();
			for (let number in list)
			{
				if (@number.Index > 0)
					Write(", ");
				Wrap(mFlowStart);
				WriteScalar(scope $"{number}", false);
			}
			EndFlowSequence();
		}
		else
		{
			for (int i < CountElements())
			{
				BeginElement(i);
				list.Add(ReadUInt(uint64.MaxValue));
				EndElement();
			}
		}
		EndKey();
	}

	// Scalars

	public void Bool(StringView key, ref bool value, bool defaultValue = false)
	{
		if (BeginKey(key, false, value == defaultValue))
		{
			if (IsOutput)
				WriteScalar(value ? "true" : "false", false);
			else
				value = ReadBool();
			EndKey();
		}
		else if (!IsOutput)
			value = defaultValue;
	}

	/// Not written if it is null.
	public void Bool(StringView key, ref bool? value)
	{
		if ((IsOutput && !value.HasValue) || !BeginKey(key, false, false))
			return;
		if (IsOutput)
			WriteScalar(value.Value ? "true" : "false", false);
		else if (Scalar != "<none>")
			value = ReadBool();
		EndKey();
	}

	public void UInt(StringView key, ref uint64 value, uint64 defaultValue = 0, uint64 max = uint32.MaxValue, bool isRequired = false)
	{
		if (!BeginKey(key, isRequired, value == defaultValue))
			return;
		if (IsOutput)
			WriteScalar(scope $"{value}", false);
		else
			value = ReadUInt(max);
		EndKey();
	}

	public void Int(StringView key, ref int64 value, int64 min = int64.MinValue, int64 max = int64.MaxValue)
	{
		if (!BeginKey(key, false, value == 0))
			return;
		if (IsOutput)
			WriteScalar(scope $"{value}", false);
		else
			value = ReadInt(min, max);
		EndKey();
	}

	/// Not written if it is null.
	public void Int(StringView key, ref int64? value)
	{
		if ((IsOutput && !value.HasValue) || !BeginKey(key, false, false))
			return;
		if (IsOutput)
			WriteScalar(scope $"{value.Value}", false);
		else if (Scalar != "<none>")
			value = ReadInt(int64.MinValue, int64.MaxValue);
		EndKey();
	}

	/// A number that has to be known, with its place.
	public void ID(StringView key, ref uint32 value, ref int pos)
	{
		if (!BeginKey(key, true, false))
			return;
		if (IsOutput)
			WriteScalar(scope $"{value}", false);
		else
		{
			pos = mCurrent.mPos;
			value = (.)ReadUInt(uint32.MaxValue);
		}
		EndKey();
	}

	/// An alignment. 0 stands for an unknown one, which is the default.
	public void Align(StringView key, ref uint64 value)
	{
		if (!BeginKey(key, false, value == 0))
			return;
		if (IsOutput)
			WriteScalar(scope $"{value}", false);
		else if ((Scalar.IsEmpty) || !(uint64.Parse(Scalar) case .Ok(out value)))
			Fail(mCurrent, "invalid number");
		else if ((value & (value &- 1)) != 0)
			Fail(mCurrent, "must be 0 or a power of two");
		EndKey();
	}

	/// An index into names.
	public void Enum(StringView key, ref uint8 value, Span<StringView> names, bool isRequired = false, bool isAlwaysWritten = false)
	{
		if (!BeginKey(key, isRequired || (IsOutput && isAlwaysWritten), value == 0))
			return;
		if (IsOutput)
			WriteScalar(names[value], false);
		else
		{
			let text = Scalar;
			bool found = false;
			for (let name in names)
			{
				if ((name == text) && !found)
				{
					value = (.)@name.Index;
					found = true;
				}
			}
			if (!found)
				Fail(mCurrent, "unknown enumerated scalar");
		}
		EndKey();
	}

	public void Text(StringView key, ref YamlText value, bool isRequired = false)
	{
		if (!BeginKey(key, isRequired, value.IsEmpty))
			return;
		if (IsOutput)
			WriteScalar(value.mText, true);
		else
			ReadText(ref value);
		EndKey();
	}

	/// A text of many lines.
	public void Block(StringView key, ref YamlText value)
	{
		if (!BeginKey(key, false, value.IsEmpty))
			return;
		if (IsOutput)
			WriteBlock(value.mText);
		else
			ReadText(ref value);
		EndKey();
	}

	// Reading of scalars

	StringView Scalar
	{
		get
		{
			if (mCurrent.IsScalar)
				return mCurrent.mText;
			Fail(mCurrent, "unexpected scalar");
			return "";
		}
	}

	void ReadText(ref YamlText value)
	{
		value.mText = Scalar;
		value.mPos = mCurrent.mPos;
		value.mEnd = mCurrent.mEnd;
	}

	bool ReadBool()
	{
		switch (Scalar)
		{
		case "y", "Y", "yes", "Yes", "YES", "on", "On", "ON", "true", "True", "TRUE": return true;
		case "n", "N", "no", "No", "NO", "off", "Off", "OFF", "false", "False", "FALSE": return false;
		default:
			Fail(mCurrent, "invalid boolean");
			return false;
		}
	}

	uint64 ReadUInt(uint64 max)
	{
		let text = Scalar;
		if (!ParseNumber(text, let value))
			Fail(mCurrent, "invalid number");
		else if (value > max)
			Fail(mCurrent, "out of range number");
		return value;
	}

	int64 ReadInt(int64 min, int64 max)
	{
		let text = Scalar;
		let isNegative = text.StartsWith('-');
		if (!ParseNumber(isNegative ? text.Substring(1) : text, let magnitude) || (magnitude > (uint64)int64.MaxValue + (isNegative ? 1 : 0)))
		{
			Fail(mCurrent, "invalid number");
			return 0;
		}
		let value = isNegative ? (int64)(0 &- magnitude) : (int64)magnitude;
		if ((value < min) || (value > max))
			Fail(mCurrent, "out of range number");
		return value;
	}

	/// Decimal, or with a prefix as in C.
	static bool ParseNumber(StringView text, out uint64 value)
	{
		value = 0;
		var digits = text;
		uint64 radix = 10;
		if (digits.StartsWith("0x") || digits.StartsWith("0X"))
			radix = 16;
		else if (digits.StartsWith("0b") || digits.StartsWith("0B"))
			radix = 2;
		else if (digits.StartsWith("0o"))
			radix = 8;
		if (radix != 10)
			digits = digits.Substring(2);
		else if ((digits.Length > 1) && digits.StartsWith('0') && digits[1].IsNumber)
		{
			radix = 8;
			digits = digits.Substring(1);
		}
		if (digits.IsEmpty)
			return false;
		for (let c in digits.RawChars)
		{
			let lower = c.ToLower;
			let digit = c.IsNumber ? (uint64)(c - '0') : ((lower >= 'a') && (lower <= 'f')) ? (uint64)(lower - 'a') + 10 : 99;
			if ((digit >= radix) || (value > (uint64.MaxValue - digit) / radix))
				return false;
			value = value * radix + digit;
		}
		return true;
	}

	static bool IsNull(StringView text) => (text == "null") || (text == "Null") || (text == "NULL") || (text == "~");

	// Writing

	void Write(StringView text)
	{
		mColumn += text.Length;
		mOut.Append(text);
	}

	bool IsInFlow => !mStates.IsEmpty && ((mStates.Back == .FlowSeqFirst) || (mStates.Back == .FlowSeqOther) || (mStates.Back == .FlowMapFirst) ||
		(mStates.Back == .FlowMapOther));

	void EndLine(StringView text)
	{
		Write(text);
		if (!IsInFlow)
			mPadding = "\n";
	}

	void StartLine()
	{
		mOut.Append('\n');
		mColumn = 0;
	}

	/// Continues a long flow list on the next line.
	void Wrap(int start)
	{
		if (mColumn <= mWrapColumn)
			return;
		mOut.Append('\n');
		mOut.Append(' ', start + 2);
		mColumn = start + 2;
	}

	void BeginContainer(State state)
	{
		mStates.Add(state);
		mPaddingBeforeContainer = mPadding;
		mPadding = "\n";
	}

	/// An empty container is written in the line of the key.
	void EndContainer(State first, StringView empty, bool isSequence)
	{
		if (mStates.Back == first)
		{
			mPadding = mPaddingBeforeContainer;
			NewLineCheck(isSequence);
			Write(empty);
			mPadding = "\n";
		}
		mStates.PopBack();
	}

	void BeginFlowSequence()
	{
		mStates.Add(.FlowSeqFirst);
		NewLineCheck();
		mFlowStart = mColumn;
		Write("[ ");
	}

	void EndFlowSequence()
	{
		mStates.PopBack();
		EndLine(" ]");
	}

	static bool IsSequence(State state) => (state == .SeqFirst) || (state == .SeqOther);

	/// Writes the space in front of a value, or a new line with its indentation and the dashes of the elements that start there.
	void NewLineCheck(bool emptySequence = false)
	{
		if (mPadding != "\n")
		{
			Write(mPadding);
			mPadding = "";
			return;
		}
		StartLine();
		mPadding = "";
		if (mStates.IsEmpty || emptySequence)
			return;
		var indent = mStates.Count - 1;
		var index = indent;
		bool mayBeNested = false;
		if (IsSequence(mStates[index]))
		{
			mayBeNested = true;
			indent++;
		}
		else if ((mStates[index] == .MapFirst) || (mStates[index] == .FlowMapFirst) || (mStates[index] == .FlowSeqFirst) || (mStates[index] == .FlowSeqOther))
		{
			mayBeNested = true;
			index--;
		}
		int dashes = 0;
		if (mayBeNested)
		{
			while ((index >= 0) && IsSequence(mStates[index]))
			{
				dashes++;
				if (mStates[index--] != .SeqFirst)
					break;
			}
		}
		for (int i = dashes; i < indent; i++)
			Write("  ");
		for (int i < dashes)
			Write("- ");
	}

	void WriteScalar(StringView text, bool mayNeedQuotes)
	{
		NewLineCheck();
		if (text.IsEmpty)
			Write("''");
		else
		{
			let quote = mayNeedQuotes ? QuoteFor(text) : 0;
			if (quote == 0)
				Write(text);
			else if (quote == '\'')
			{
				Write("'");
				var rest = text;
				while (true)
				{
					let index = rest.IndexOf('\'');
					if (index < 0)
						break;
					Write(rest.Substring(0, index));
					Write("''");
					rest.RemoveFromStart(index + 1);
				}
				Write(rest);
				Write("'");
			}
			else
			{
				Write("\"");
				let escaped = scope String();
				Escape(text, escaped);
				Write(escaped);
				Write("\"");
			}
		}
		EndLine("");
	}

	void WriteBlock(StringView text)
	{
		if (!mStates.IsEmpty)
			NewLineCheck();
		Write(" |");
		let indent = Math.Max(mStates.Count, 1) * 2;
		var rest = text;
		while (!rest.IsEmpty)
		{
			let index = rest.IndexOf('\n');
			StartLine();
			mOut.Append(' ', indent);
			Write((index < 0) ? rest : rest.Substring(0, index));
			if (index < 0)
				break;
			rest.RemoveFromStart(index + 1);
		}
		EndLine("");
	}

	static void Escape(StringView text, String buffer)
	{
		for (let c in text.RawChars)
		{
			switch (c)
			{
			case '\\': buffer.Append("\\\\");
			case '"': buffer.Append("\\\"");
			case '\0': buffer.Append("\\0");
			case '\a': buffer.Append("\\a");
			case '\b': buffer.Append("\\b");
			case '\t': buffer.Append("\\t");
			case '\n': buffer.Append("\\n");
			case '\v': buffer.Append("\\v");
			case '\f': buffer.Append("\\f");
			case '\r': buffer.Append("\\r");
			case (char8)0x1B: buffer.Append("\\e");
			default:
				if ((uint8)c < 0x20)
					buffer.AppendF($"\\x{(uint8)c:X2}");
				else
					buffer.Append(c);
			}
		}
	}

	/// The quotes that text needs, 0 if there is no need.
	static char8 QuoteFor(StringView text)
	{
		char8 quote = 0;
		if (text[0].IsWhiteSpace || text[text.Length - 1].IsWhiteSpace || IsNull(text) || IsBool(text) || IsNumeric(text) ||
			"-?:\\,[]{}#&*!|>'\"%@`".Contains(text[0]))
			quote = '\'';
		for (let c in text.RawChars)
		{
			if (c.IsLetterOrDigit && ((uint8)c < 0x80))
				continue;
			switch (c)
			{
			case '_', '-', '^', '.', ',', ' ', '\t': continue;
			default:
				if (((uint8)c < 0x20) || ((uint8)c >= 0x7F))
					return '"';
				quote = '\'';
			}
		}
		return quote;
	}

	static bool IsBool(StringView text)
	{
		switch (text)
		{
		case "true", "True", "TRUE", "false", "False", "FALSE": return true;
		default: return false;
		}
	}

	static bool SkipDigits(ref StringView text)
	{
		let length = text.Length;
		while (!text.IsEmpty && text[0].IsNumber)
			text.RemoveFromStart(1);
		return text.Length != length;
	}

	/// Whether other readers take the text for a number.
	static bool IsNumeric(StringView text)
	{
		if ((text == ".nan") || (text == ".NaN") || (text == ".NAN"))
			return true;
		var tail = (text.StartsWith('-') || text.StartsWith('+')) ? text.Substring(1) : text;
		if (tail.IsEmpty)
			return false;
		if ((tail == ".inf") || (tail == ".Inf") || (tail == ".INF"))
			return true;
		if (text.StartsWith("0o") || text.StartsWith("0x"))
		{
			for (let c in text.Substring(2).RawChars)
			{
				if (text[1] == 'o' ? !((c >= '0') && (c <= '7')) : !(c.IsNumber || ((c.ToLower >= 'a') && (c.ToLower <= 'f'))))
					return false;
			}
			return text.Length > 2;
		}
		let hasDigits = SkipDigits(ref tail);
		if (tail.StartsWith('.'))
		{
			tail.RemoveFromStart(1);
			if (!SkipDigits(ref tail) && !hasDigits)
				return false;
		}
		else if (!hasDigits)
			return false;
		if (tail.IsEmpty)
			return true;
		if (tail[0].ToLower != 'e')
			return false;
		tail.RemoveFromStart(1);
		if (tail.StartsWith('-') || tail.StartsWith('+'))
			tail.RemoveFromStart(1);
		return SkipDigits(ref tail) && tail.IsEmpty;
	}
}
