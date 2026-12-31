// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/IR/DIExpressionOptimizer.cpp and the functions of DIExpression in llvm/lib/IR/DebugInfoMetadata.cpp that
// add operations
using System;
using System.Collections;
using BeefLLVM.ADT;

namespace BeefLLVM.IR;

extension DIExpr
{
	public const uint64 cAnd = 0x1A, cDiv = 0x1B, cMod = 0x1D, cMul = 0x1E, cOr = 0x21, cXor = 0x27, cNot = 0x20, cEq = 0x29, cGe = 0x2A, cGt = 0x2B,
		cLe = 0x2C, cLt = 0x2D, cNe = 0x2E, cLit0 = 0x30;
	public const uint64 cEncodingSigned = 5, cEncodingUnsigned = 7;

	public static int SizeAt(List<uint64> elements, int index) => 1 + DIExpressionText.NumArgs(elements[index]);

	public static int GetNumElements(MDNode expression) => GetElements(expression, .. scope .()).Count;

	/// One more than the highest location number, or 0 for expressions about a single location.
	public static uint64 GetNumLocationOperands(MDNode expression)
	{
		uint64 result = 0;
		let elements = GetElements(expression, .. scope .());
		for (int i = 0; i < elements.Count; i += SizeAt(elements, i))
		{
			if (elements[i] == cArg)
				result = Math.Max(result, elements[i + 1] + 1);
		}
		return result;
	}

	public static void AppendOffset(List<uint64> elements, int64 offset)
	{
		if (offset > 0)
			elements.AddRange(scope uint64[](cPlusUconst, (uint64)offset));
		else if (offset < 0)
			elements.AddRange(scope uint64[](cConstu, 0 &- (uint64)offset, cMinus));
	}

	/// Operations that extend or truncate an integer.
	public static void AppendExtOps(List<uint64> elements, int fromBits, int toBits, bool isSigned)
	{
		let encoding = isSigned ? cEncodingSigned : cEncodingUnsigned;
		elements.AddRange(scope uint64[](cConvert, (uint64)fromBits, encoding, cConvert, (uint64)toBits, encoding));
	}

	/// Applies ops to a location before the expression uses it. The result is a value and not an address if stackValue is set.
	public static MDNode AppendOpsToArg(MDNode expression, List<uint64> ops, uint64 argument, bool stackValue)
	{
		var stackValue;
		let elements = GetElements(expression, .. scope .());
		bool isVariadic = false;
		for (int i = 0; i < elements.Count; i += SizeAt(elements, i))
			isVariadic |= elements[i] == cArg;
		let result = scope List<uint64>();
		if (!isVariadic)
		{
			result.AddRange(ops);
			stackValue &= !ops.IsEmpty;
		}
		for (int i = 0; i < elements.Count; i += SizeAt(elements, i))
		{
			if (stackValue)
			{
				if (elements[i] == cStackValue)
					stackValue = false;
				else if (elements[i] == cFragment)
				{
					result.Add(cStackValue);
					stackValue = false;
				}
			}
			result.AddRange(elements.GetRange(i, SizeAt(elements, i)));
			if (isVariadic && (elements[i] == cArg) && (elements[i + 1] == argument))
				result.AddRange(ops);
		}
		if (stackValue)
			result.Add(cStackValue);
		return Get(expression.mContext, result);
	}

	/// The expression followed by an extension or truncation of its value.
	public static MDNode AppendExt(MDNode expression, int fromBits, int toBits, bool isSigned)
	{
		let elements = GetElements(expression, .. scope .());
		let head = elements.Count - (GetFragment(expression).HasValue ? 3 : 0);
		let needsDeref = (head > 0) && (elements[head - 1] != cStackValue);
		let ops = scope List<uint64>();
		if (needsDeref)
			ops.Add(cDeref);
		AppendExtOps(ops, fromBits, toBits, isSigned);
		if (needsDeref || (head == 0))
			ops.Add(cStackValue);
		// They go in front of stack_value and the fragment.
		var position = head;
		for (int i = 0; i < head; i += SizeAt(elements, i))
		{
			if (elements[i] == cStackValue)
			{
				position = i;
				break;
			}
		}
		elements.Insert(position, ops);
		return FoldConstantMath(Get(expression.mContext, elements));
	}

	// Constant folding

	static bool IsNeutral(uint64 op, uint64 value)
	{
		switch (op)
		{
		case cPlus, cMinus, cShl, cShr: return value == 0;
		case cMul, cDiv: return value == 1;
		default: return false;
		}
	}

	/// Null when the result does not fit.
	static uint64? FoldOperation(uint64 a, uint64 b, uint64 op)
	{
		switch (op)
		{
		case cPlus: return (a > uint64.MaxValue - b) ? null : a + b;
		case cMinus: return (a < b) ? null : a - b;
		case cShl: return ((b >= 64) || (((a << (int)b) >> (int)b) != a)) ? null : a << (int)b;
		case cShr: return ((b >= 64) || (((a >> (int)b) << (int)b) != a)) ? null : a >> (int)b;
		case cMul: return ((a != 0) && (b > uint64.MaxValue / a)) ? null : a * b;
		case cDiv: return (b == 0) ? null : a / b;
		default: return null;
		}
	}

	static bool IsFoldableAndCommutative(uint64 a, uint64 b) => (a == b) && ((a == cPlus) || (a == cMul));

	/// Joins operations with constants and drops those without effect.
	public static MDNode FoldConstantMath(MDNode expression)
	{
		let elements = GetElements(expression, .. scope .());
		let ops = scope List<uint64>();
		for (int i = 0; i < elements.Count; i += SizeAt(elements, i))
		{
			if ((elements[i] >= cLit0) && (elements[i] < cLit0 + 32))
				ops.AddRange(scope uint64[](cConstu, elements[i] - cLit0));
			else if (elements[i] == cPlusUconst)
				ops.AddRange(scope uint64[](cConstu, elements[i + 1], cPlus));
			else
				ops.AddRange(elements.GetRange(i, SizeAt(elements, i)));
		}

		int at = 0;
		while (at < ops.Count)
		{
			if (ops[at] != cConstu)
			{
				at += SizeAt(ops, at);
				continue;
			}
			// The places of the operations that follow, as far as there are any.
			int[6] places = .(at, );
			int count = 1;
			while ((count < 6) && (places[count - 1] + SizeAt(ops, places[count - 1]) < ops.Count))
			{
				places[count] = places[count - 1] + SizeAt(ops, places[count - 1]);
				count++;
			}
			if (count < 2)
				break;
			let first = ops[at + 1];
			uint64 Op(int index) => ops[places[index]];
			if (IsNeutral(Op(1), first))
			{
				ops.RemoveRange(at, 3);
				at = 0;
				continue;
			}
			// Where the second constant and the operations to drop are, for: a b op; a op b op; a op arg op b op.
			int second = 0;
			if ((count >= 3) && (Op(1) == cConstu))
				second = 1;
			else if ((count >= 4) && (Op(2) == cConstu) && IsFoldableAndCommutative(Op(1), Op(3)))
				second = 2;
			else if ((count >= 6) && (Op(4) == cConstu) && (Op(2) == cArg) && IsFoldableAndCommutative(Op(1), Op(3)) &&
				IsFoldableAndCommutative(Op(3), Op(5)))
				second = 4;
			if (second != 0)
			{
				let folded = FoldOperation(first, ops[places[second] + 1], (second == 1) ? Op(2) : Op(1));
				if (folded.HasValue)
				{
					ops.RemoveRange(places[second], 3);
					ops[at + 1] = folded.Value;
					at = 0;
					continue;
				}
			}
			at += 2;
		}

		let result = scope List<uint64>();
		for (int i = 0; i < ops.Count; )
		{
			let size = SizeAt(ops, i);
			if ((ops[i] == cConstu) && (ops[i + 1] == 0))
				result.Add(cLit0);
			else if ((ops[i] == cConstu) && (i + 2 < ops.Count) && (ops[i + 2] == cPlus))
			{
				result.AddRange(scope uint64[](cPlusUconst, ops[i + 1]));
				i += 3;
				continue;
			}
			else
				result.AddRange(ops.GetRange(i, size));
			i += size;
		}
		return Get(expression.mContext, result);
	}
}
