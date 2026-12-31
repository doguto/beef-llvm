// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the range functions of llvm/include/llvm/ADT/STLExtras.h for the users and operands of nodes
using System;
using System.Collections;
using BeefLLVM.CodeGen;

namespace BeefLLVM.IR;

extension Algorithms
{
	public static bool AnyOf(SDUserEnumerator users, delegate bool(SDNode) condition)
	{
		for (let user in users)
		{
			if (condition(user))
				return true;
		}
		return false;
	}

	public static bool AllOf(SDUserEnumerator users, delegate bool(SDNode) condition)
	{
		for (let user in users)
		{
			if (!condition(user))
				return false;
		}
		return true;
	}

	public static bool NoneOf(SDUserEnumerator users, delegate bool(SDNode) condition) => !AnyOf(users, condition);

	public static bool AnyOf(SDOperandEnumerator operands, delegate bool(SDValue) condition)
	{
		for (let operand in operands)
		{
			if (condition(operand))
				return true;
		}
		return false;
	}

	public static bool AllOf(SDOperandEnumerator operands, delegate bool(SDValue) condition)
	{
		for (let operand in operands)
		{
			if (!condition(operand))
				return false;
		}
		return true;
	}

	public static bool AllEqual(SDOperandEnumerator operands)
	{
		SDValue? first = null;
		for (let operand in operands)
		{
			if (!first.HasValue)
				first = operand;
			else if (first.Value != operand)
				return false;
		}
		return true;
	}
}
