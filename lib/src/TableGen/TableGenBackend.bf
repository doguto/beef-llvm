// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/TableGen/TableGenBackend.cpp
using System;

namespace BeefLLVM.TableGen;

static class TableGenBackend
{
	static void AppendLine(String strBuffer, StringView prefix, char8 fill, StringView suffix)
	{
		strBuffer.Append(prefix);
		strBuffer.Append(fill, 80 - prefix.Length - suffix.Length);
		strBuffer.Append(suffix);
		strBuffer.Append('\n');
	}

	/// Appends the comment at the top of a generated file.
	public static void AppendSourceFileHeader(String strBuffer, StringView description, RecordKeeper records = null)
	{
		void Append(StringView text) => AppendLine(strBuffer, scope $"|* {text}", ' ', " *|");

		AppendLine(strBuffer, "/*===- TableGen'erated file ", '-', "*- C++ -*-===*\\");
		Append("");
		for (int position = 0; position < description.Length; position += 74)
			Append(description.Substring(position, Math.Min(74, description.Length - position)));
		Append("");
		Append("Automatically generated file, do not edit!");
		if ((records != null) && !records.mInputName.IsEmpty)
			Append(scope $"From: {StringView(records.mInputName).Substring(records.mInputName.LastIndexOf('/') + 1)}");
		Append("");
		AppendLine(strBuffer, "\\*===", '-', "===*/");
		strBuffer.Append('\n');
	}
}
