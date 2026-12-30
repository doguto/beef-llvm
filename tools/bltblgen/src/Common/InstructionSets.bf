// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the set operators of llvm/utils/TableGen/Common/CodeGenSchedule.cpp
using System;
using System.Collections;
using BeefLLVM.Support;
using BeefLLVM.TableGen;

namespace bltblgen;

/// The operators for sets of instructions in the records of a scheduling model.
static class InstructionSets
{
	public static void AddOperators(SetTheory sets, CodeGenTarget target)
	{
		sets.AddOperator("instrs", new (sets, expr, result, loc) => sets.Evaluate(expr.Args, result, loc));
		sets.AddOperator("instregex", new (sets, expr, result, loc) => MatchNames(target, expr, result, loc));
	}

	/// Whether there is a | or ? outside of parentheses.
	static bool HasTopLevelChoice(StringView pattern)
	{
		int depth = 0;
		for (let c in pattern.RawChars)
		{
			if (c == '(')
				depth++;
			else if (c == ')')
				depth--;
			else if ((depth == 0) && ((c == '|') || (c == '?')))
				return true;
		}
		return false;
	}

	/// The first of the sorted instructions whose name is not before a prefix.
	static int FindFirst(Span<CodeGenInstruction> instructions, StringView prefix)
	{
		int low = 0, high = instructions.Length;
		while (low < high)
		{
			let middle = (low + high) / 2;
			if (Record.CompareNames(instructions[middle].Name, prefix) < 0)
				low = middle + 1;
			else
				high = middle;
		}
		return low;
	}

	/// Finds the instructions whose names start with a match of a pattern.
	static void MatchNames(CodeGenTarget target, DagInit expr, RecSet result, Span<SMLoc> loc)
	{
		let diag = target.mDef.mRecords.mDiag;
		Span<CodeGenInstruction> all = target.Instructions;
		let fixedCount = TargetOpcodes.cNames.Count;
		for (let arg in expr.Args)
		{
			let str = arg as StringInit;
			if (str == null)
				diag.Fatal(loc, scope $"instregex requires pattern string: {expr}");
			var pattern = str.mValue;
			let hasAnchor = pattern.StartsWith('^');
			if (hasAnchor)
				pattern = pattern.Substring(1);

			// The names are sorted, so only those with the plain text at the start of the pattern need a look.
			int prefixLength = 0;
			while ((prefixLength < pattern.Length) && !StringView("()^$|*+?.[]\\{}").Contains(pattern[prefixLength]))
				prefixLength++;
			if ((prefixLength > 0) && (prefixLength < pattern.Length) && StringView("+*?").Contains(pattern[prefixLength]))
				prefixLength--;
			if (HasTopLevelChoice(pattern))
				prefixLength = 0;
			let prefix = pattern.Substring(0, prefixLength);
			let rest = pattern.Substring(prefixLength);
			Regex regex = null;
			if (!rest.IsEmpty)
				regex = scope:: .(hasAnchor ? scope:: $"^{rest}" : scope:: $"^({rest})");

			bool hasMatch = false;
			bool TryAdd(CodeGenInstruction instruction)
			{
				if (!instruction.Name.StartsWith(prefix))
					return false;
				if ((regex == null) || regex.Match(instruction.Name.Substring(prefixLength)))
				{
					result.Add(instruction.mDef);
					hasMatch = true;
				}
				return true;
			}
			for (let instruction in all.Slice(0, fixedCount))
				TryAdd(instruction);
			void AddRange(Span<CodeGenInstruction> range)
			{
				for (int i = FindFirst(range, prefix); (i < range.Length) && TryAdd(range[i]); i++) {}
			}
			AddRange(all.Slice(fixedCount, target.PseudoCount));
			AddRange(all.Slice(fixedCount + target.PseudoCount));
			if (!hasMatch)
				diag.Fatal(loc, scope $"instregex has no matches: {pattern}");
		}
	}
}
