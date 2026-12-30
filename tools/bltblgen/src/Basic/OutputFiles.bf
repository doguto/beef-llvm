// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of TableGenOutputFiles in llvm/include/llvm/TableGen/Main.h
using System;
using System.Collections;

namespace bltblgen;

/// What a backend generates: a main file and others next to it.
class OutputFiles
{
	public String mMain = new .() ~ delete _;
	/// The name of the main file without its extension, which starts the names of the others.
	public String mPrefix = new .() ~ delete _;
	public List<(StringView suffix, String text)> mOthers = new .() ~
	{
		for (let file in _)
			delete file.text;
		delete _;
	};

	public String Add(StringView suffix)
	{
		let text = new String();
		mOthers.Add((suffix, text));
		return text;
	}
}
