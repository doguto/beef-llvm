// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of writeDIExpression in llvm/lib/IR/AsmWriter.cpp and DIExpression::isValid in llvm/lib/IR/DebugInfoMetadata.cpp
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;

namespace BeefLLVM.IR;

/// The elements of a DIExpression and their text form.
static class DIExpressionText
{
	const uint64 cReg0 = 0x50, cBreg0 = 0x70, cRegx = 0x90, cBregx = 0x92, cStackValue = 0x9F, cSwap = 0x16;
	const uint64 cFragment = 0x1000, cConvert = 0x1001, cTagOffset = 0x1002, cEntryValue = 0x1003, cImplicitPointer = 0x1004, cArg = 0x1005,
		cExtractBitsSext = 0x1006, cExtractBitsZext = 0x1007;

	public static int NumArgs(uint64 op)
	{
		if ((op >= cBreg0) && (op < cBreg0 + 32))
			return 1;
		switch (op)
		{
		case cConvert, cFragment, cExtractBitsSext, cExtractBitsZext, cBregx: return 2;
		// constu, consts, deref_size, plus_uconst
		case 0x10, 0x11, 0x94, 0x23, cTagOffset, cEntryValue, cArg, cRegx: return 1;
		default: return 0;
		}
	}

	static bool IsSimple(uint64 op)
	{
		switch (op)
		{
		case cImplicitPointer, cConvert, cArg, cTagOffset, cExtractBitsSext, cExtractBitsZext, cRegx, cBregx,
			0x10, 0x11, // constu, consts
			0x23, 0x22, 0x1C, 0x1E, 0x1B, 0x1D, // plus_uconst, plus, minus, mul, div, mod
			0x21, 0x1A, 0x27, 0x24, 0x25, 0x26, // or, and, xor, shl, shr, shra
			0x06, 0x94, 0x18, // deref, deref_size, xderef
			0x30, 0x20, 0x12, 0x97, 0x14, 0x17, // lit0, not, dup, push_object_address, over, rot
			0x29, 0x2E, 0x2B, 0x2A, 0x2D, 0x2C, 0x1F, 0x19: // eq, ne, gt, ge, lt, le, neg, abs
			return true;
		default: return false;
		}
	}

	public static bool IsValid(Span<uint64> elements)
	{
		int next = 0;
		for (int i = 0; i < elements.Length; i = next)
		{
			let op = elements[i];
			next = i + 1 + NumArgs(op);
			if (next > elements.Length)
				return false;
			if ((op >= cReg0) && (op < cBreg0 + 32))
				return true;
			switch (op)
			{
			case cFragment: return next == elements.Length;
			case cStackValue:
				if ((next != elements.Length) && (elements[next] != cFragment))
					return false;
			case cSwap:
				if (elements.Length == 1)
					return false;
			case cEntryValue:
				let first = ((elements[0] == cArg) && (elements.Length > 1) && (elements[1] == 0)) ? 2 : 0;
				return (i == first) && (elements[i + 1] == 1);
			default:
				if (!IsSimple(op))
					return false;
			}
		}
		return true;
	}

	static void AppendName(uint64 value, Span<(StringView, uint32)> names, String strBuffer)
	{
		for (let (name, number) in names)
		{
			if (number == value)
			{
				strBuffer.Append(name);
				return;
			}
		}
	}

	/// Writes operation names if the expression is valid, and plain numbers otherwise.
	public static void Print(Span<uint64> elements, String strBuffer)
	{
		let isValid = IsValid(elements);
		int args = 0;
		uint64 op = 0;
		for (let element in elements)
		{
			if (@element.Index > 0)
				strBuffer.Append(", ");
			if (isValid && (args == 0))
			{
				op = element;
				args = NumArgs(op);
				AppendName(op, DwarfNames.cOperation, strBuffer);
				continue;
			}
			args--;
			if (isValid && (op == cConvert) && (args == 0))
				AppendName(element, DwarfNames.cEncoding, strBuffer);
			else
				element.ToString(strBuffer);
		}
	}
}
