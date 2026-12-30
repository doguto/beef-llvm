// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/DecoderTableEmitter.cpp
using System;
using System.Collections;
using BeefLLVM.TableGen;

namespace bltblgen;

/// Writes the steps of decoders as tables of bytes.
class DecoderTableEmitter
{
	const int cCommentColumn = 45;

	String mOutput;
	/// Whether any table has steps of these kinds.
	public bool mHasCheckPredicate;
	public bool mHasSoftFail;
	/// How many digits the position in a comment has.
	int mIndexWidth;
	/// The number of bytes written so far.
	int mPosition;
	/// The position of the first byte in the current row.
	int mRowPosition;
	/// Where the current line starts in the output.
	int mLineStart;

	public this(String output)
	{
		mOutput = output;
	}

	static int GetSize(uint64 value)
	{
		int size = 1;
		for (var rest = value >> 7; rest != 0; rest >>= 7)
			size++;
		return size;
	}

	/// The number of bytes of a step with its children.
	static int GetSize(DecoderNode node)
	{
		if (node.mSize >= 0)
			return node.mSize;
		int size = 0;
		let children = node.mChildren;
		switch (node.mKind)
		{
		case .CheckAny:
			for (let child in children)
			{
				let childSize = GetSize(child);
				size += childSize;
				if (@child.Index < children.Length - 1)
					size += 1 + GetSize((uint64)childSize);
			}
		case .CheckAll:
			for (let child in children)
				size += GetSize(child);
		case .CheckField:
			size = 2 + GetSize((uint64)node.mStart) + GetSize(node.mValue);
		case .SwitchField:
			size = 2 + GetSize((uint64)node.mStart);
			for (let child in children)
			{
				let childSize = GetSize(child);
				// The last child has 0 in place of its size.
				let isLast = @child.Index == children.Length - 1;
				size += GetSize(node.mCases[@child.Index]) + GetSize(isLast ? 0 : (uint64)childSize) + childSize;
			}
		case .CheckPredicate:
			size = 1 + GetSize(node.mValue);
		case .SoftFail, .Decode:
			size = 1 + GetSize(node.mValue) + GetSize(node.mSecondValue);
		}
		return node.mSize = size;
	}

	void StartRow(StringView opcode = "")
	{
		mRowPosition = mPosition;
		mOutput.Append("  ");
		if (opcode.IsEmpty)
			return;
		mOutput.AppendF($"{opcode}, ");
		mPosition++;
	}

	void AppendByte(uint8 value)
	{
		mOutput.AppendF($"{value}, ");
		mPosition++;
	}

	void AppendNumber(uint64 value)
	{
		var rest = value;
		for (; rest >= 0x80; rest >>= 7)
			AppendByte((.)(rest & 0x7F) | 0x80);
		AppendByte((.)rest);
	}

	/// Ends the line with a comment about the current row.
	void AppendComment(int indent, StringView text)
	{
		if (mOutput.Length - mLineStart > cCommentColumn)
		{
			mOutput.Append('\n');
			mLineStart = mOutput.Length;
		}
		mOutput.Append(' ', Math.Max(cCommentColumn - (mOutput.Length - mLineStart), 1));
		let position = mRowPosition.ToString(.. scope .());
		mOutput.Append("// ");
		mOutput.Append(' ', Math.Max(mIndexWidth - position.Length, 0));
		mOutput.AppendF($"{position}: ");
		mOutput.Append(' ', indent);
		mOutput.AppendF($"{text}\n");
		mLineStart = mOutput.Length;
	}

	static void AppendRange(String strBuffer, DecoderNode node)
	{
		if (node.mCount == 1)
			strBuffer.AppendF($"[{node.mStart}]");
		else
			strBuffer.AppendF($"[{node.mStart + node.mCount - 1}:{node.mStart}]");
	}

	static void AppendHex(String strBuffer, uint64 value, int digits = 1)
	{
		let text = value.ToString(.. scope .(), "x", null);
		strBuffer.Append("0x");
		strBuffer.Append('0', Math.Max(digits - text.Length, 0));
		strBuffer.Append(text);
	}

	void AppendNode(DecoderNode node, int indent)
	{
		let children = node.mChildren;
		let comment = scope String();
		switch (node.mKind)
		{
		case .CheckAny:
			if (children.Length == 1)
			{
				AppendNode(children[0], indent);
				return;
			}
			for (int i < children.Length)
			{
				// The last child fails out of the enclosing scope.
				if (i < children.Length - 1)
				{
					StartRow("OPC_Scope");
					AppendNumber((.)GetSize(children[i]));
				}
				AppendComment(indent, (i == 0) ? "try {" : "} else try {");
				AppendNode(children[i], indent + 1);
			}
			AppendComment(indent, "}");
		case .CheckAll:
			for (let child in children)
				AppendNode(child, indent);
		case .SwitchField:
			StartRow("OPC_SwitchField");
			AppendNumber((.)node.mStart);
			AppendByte((.)node.mCount);
			let range = AppendRange(.. scope .(), node);
			AppendComment(indent, scope $"switch Inst{range} {{");
			for (int i < children.Length)
			{
				StartRow();
				AppendNumber(node.mCases[i]);
				AppendNumber((i == children.Length - 1) ? 0 : (.)GetSize(children[i]));
				comment.Set("case ");
				AppendHex(comment, node.mCases[i]);
				comment.Append(": {");
				AppendComment(indent, comment);
				AppendNode(children[i], indent + 1);
				AppendComment(indent, "}");
			}
			AppendComment(indent, scope $"}} // switch Inst{range}");
		case .CheckField:
			StartRow("OPC_CheckField");
			AppendNumber((.)node.mStart);
			AppendByte((.)node.mCount);
			AppendNumber(node.mValue);
			comment.Append("check Inst");
			AppendRange(comment, node);
			comment.Append(" == ");
			AppendHex(comment, node.mValue);
			AppendComment(indent, comment);
		case .CheckPredicate:
			mHasCheckPredicate = true;
			StartRow("OPC_CheckPredicate");
			AppendNumber(node.mValue);
			AppendComment(indent, scope $"check predicate {node.mValue}");
		case .SoftFail:
			mHasSoftFail = true;
			StartRow("OPC_SoftFail");
			AppendNumber(node.mValue);
			AppendNumber(node.mSecondValue);
			comment.Append("softfail pos=");
			AppendHex(comment, node.mValue, 8);
			comment.Append(" neg=");
			AppendHex(comment, node.mSecondValue, 8);
			AppendComment(indent, comment);
		case .Decode:
			StartRow("OPC_Decode");
			AppendNumber(node.mValue);
			AppendNumber(node.mSecondValue);
			AppendComment(indent, scope $"decode to {node.mName} using decoder {node.mSecondValue}");
		}
	}

	/// Appends a table. It starts with the width of the encodings, unless that is 0.
	public void AppendTable(StringView name, int width, DecoderNode root)
	{
		let size = GetSize(root) + ((width > 0) ? GetSize((uint64)width) : 0);
		mOutput.AppendF($"static const uint8_t {name}[{size}] = {{\n");
		mLineStart = mOutput.Length;
		mIndexWidth = size.ToString(.. scope .()).Length;
		mPosition = 0;
		if (width > 0)
		{
			StartRow();
			AppendNumber((.)width);
			AppendComment(0, scope $"BitWidth {width}");
		}
		AppendNode(root, 0);
		Runtime.Assert(mPosition == size);
		mOutput.Append("};\n");
	}
}
