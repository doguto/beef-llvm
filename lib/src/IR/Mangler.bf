// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/IR/Mangler.cpp
using System;
using BeefLLVM.Support;
using BeefLLVM.TargetParser;

namespace BeefLLVM.IR;

extension DataLayout
{
	// What the mangling mode says about the names of symbols

	public bool IsWinCOFFX86 => mMangling == 'x';
	/// True for both modes for Windows.
	public bool KeepsLeadingQuestionMark => (mMangling == 'w') || (mMangling == 'x');

	/// The character in front of the names of globals, or 0.
	public char8 GlobalPrefix => ((mMangling == 'o') || (mMangling == 'x')) ? '_' : '\0';

	/// What keeps the name of a private global out of the symbol table.
	public StringView PrivateGlobalPrefix
	{
		get
		{
			switch (mMangling)
			{
			case 'e', 'w': return ".L";
			case 'l': return "L#";
			case 'm': return "$";
			case 'o', 'x': return "L";
			case 'a': return "L..";
			default: return "";
			}
		}
	}
	public StringView LinkerPrivateGlobalPrefix => (mMangling == 'o') ? "l" : "";
}

/// Turns the names of globals into those of symbols.
static class Mangler
{
	static void AppendName(String strBuffer, StringView name, StringView privatePrefix, DataLayout layout, char8 globalPrefix)
	{
		// No need to do anything special if the global has the special "do not mangle" flag in the name.
		if (name.StartsWith('\x01'))
		{
			strBuffer.Append(name.Substring(1));
			return;
		}
		strBuffer.Append(privatePrefix);
		if ((globalPrefix != '\0') && !(layout.KeepsLeadingQuestionMark && name.StartsWith('?')))
			strBuffer.Append(globalPrefix);
		strBuffer.Append(name);
	}

	/// Appends the symbol for the name of a function of the library.
	public static void AppendName(String strBuffer, StringView name, DataLayout layout) => AppendName(strBuffer, name, "", layout, layout.GlobalPrefix);

	/// Microsoft fastcall and stdcall functions require a suffix on their name indicating the number of bytes of arguments they take.
	static void AppendByteCountSuffix(String strBuffer, IRFunction func, DataLayout layout)
	{
		uint64 total = 0;
		let pointerSize = (uint64)layout.PointerBits() / 8;
		for (let arg in func.mArgs)
		{
			// For the purposes of the byte count suffix, structs returned by pointer do not count as function arguments.
			if (arg.HasAttribute(.StructRet))
				continue;
			// 'Dereference' type in case of byval or inalloca parameter attribute.
			let size = layout.AllocSize(arg.HasPassPointeeByValueCopyAttr ? arg.PassPointeeByValueCopyType : arg.mType);
			// Size should be aligned to pointer size.
			total += MathExtras.AlignTo(size, pointerSize);
		}
		strBuffer.AppendF("@{}", total);
	}

	/// number is that of a global without a name. canBePrivate is false if the linker has to see the symbol even if the global is private.
	public static void AppendName(String strBuffer, GlobalValue global, DataLayout layout, int number, bool canBePrivate = true)
	{
		let privatePrefix = (global.mLinkage != .Private) ? "" : (canBePrivate ? layout.PrivateGlobalPrefix : layout.LinkerPrivateGlobalPrefix);
		let name = global.Name;
		if (name.IsEmpty)
		{
			AppendName(strBuffer, scope $"__unnamed_{number}", privatePrefix, layout, layout.GlobalPrefix);
			return;
		}
		// Mangle functions with Microsoft calling conventions specially. Only do this mangling for x86_64 vectorcall and 32-bit x86.
		var func = global.AliaseeObject as IRFunction;
		// Don't add byte count suffixes when '\01' or '?' are in the first character.
		if (name.StartsWith('\x01') || (layout.KeepsLeadingQuestionMark && name.StartsWith('?')))
			func = null;
		let convention = (func != null) ? func.mCallingConv : CallingConv.cC;
		if (!layout.IsWinCOFFX86 && (convention != CallingConv.cX86VectorCall))
			func = null;
		var prefix = layout.GlobalPrefix;
		if (func != null)
		{
			if (convention == CallingConv.cX86FastCall)
				prefix = '@'; // fastcall functions have an @ prefix instead of _.
			else if (convention == CallingConv.cX86VectorCall)
				prefix = '\0'; // vectorcall functions have no prefix.
		}
		AppendName(strBuffer, name, privatePrefix, layout, prefix);
		if (func == null)
			return;
		// If we are supposed to add a microsoft-style suffix for stdcall, fastcall, or vectorcall, add it. These functions have a suffix of @N where N is
		// the cumulative byte size of all of the parameters to the function in decimal.
		if (convention == CallingConv.cX86VectorCall)
			strBuffer.Append('@'); // vectorcall functions use a double @ suffix.
		let type = func.FunctionType;
		let count = func.mArgs.Count;
		if (((convention == CallingConv.cX86FastCall) || (convention == CallingConv.cX86StdCall) || (convention == CallingConv.cX86VectorCall)) &&
			// "Pure" variadic functions do not receive @0 suffix.
			(!type.mVarArg || (count == 0) || ((count == 1) && HasStructReturn(func))))
			AppendByteCountSuffix(strBuffer, func, layout);
	}

	static bool HasStructReturn(IRFunction func)
	{
		for (int i < Math.Min(func.mArgs.Count, 2))
		{
			if (func.mArgs[i].HasAttribute(.StructRet))
				return true;
		}
		return false;
	}
}
