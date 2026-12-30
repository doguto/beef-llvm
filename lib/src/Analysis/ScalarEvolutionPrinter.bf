// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/ScalarEvolution.cpp (print<scalar-evolution>)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;

namespace BeefLLVM.Analysis;

extension ScalarEvolution
{
	/// Whether the printer includes the values of all instructions (scalar-evolution-classify-expressions).
	public bool mClassifyExpressions = true;

	void PrintWithRanges(SCEV s, String text)
	{
		s.Print(text);
		if (s is SCEVCouldNotCompute)
			return;
		text.AppendF($" U: {GetUnsignedRange(s)} S: {GetSignedRange(s)}");
	}

	static void PrintWithTypeHint(SCEV s, String text)
	{
		if (s is SCEVConstant)
			text.AppendF($"{s.mType} ");
		s.Print(text);
	}

	static StringView GetName(LoopDisposition disposition)
	{
		switch (disposition)
		{
		case .LoopVariant: return "Variant";
		case .LoopInvariant: return "Invariant";
		case .LoopComputable: return "Computable";
		}
	}

	public override void ToString(String strBuffer)
	{
		if (mClassifyExpressions)
		{
			strBuffer.Append("Classifying expressions for: ");
			AsmWriter.PrintOperand(mFunc, strBuffer, false);
			strBuffer.Append("\n");
			let writer = AsmWriter.ForFunction(mFunc, strBuffer);
			defer delete writer;
			for (let block in mFunc.Blocks)
			{
				for (var inst = block.mFirst; inst != null; inst = inst.mNext)
				{
					if (IsSCEVable(inst.mType) && !(inst is CmpInst))
						PrintInstruction(inst, writer, strBuffer);
				}
			}
		}
		strBuffer.Append("Determining loop execution counts for: ");
		AsmWriter.PrintOperand(mFunc, strBuffer, false);
		strBuffer.Append("\n");
		for (let loop in mLI.mTopLevel)
			PrintLoopInfo(loop, strBuffer);
	}

	void PrintInstruction(Instruction inst, AsmWriter writer, String text)
	{
		writer.WriteInstruction(inst);
		text.Append("\n  -->  ");
		let s = GetSCEV(inst);
		PrintWithRanges(s, text);

		let loop = mLI.GetLoop(inst.mParent);
		let atUse = GetSCEVAtScope(s, loop);
		if (atUse != s)
		{
			text.Append("  -->  ");
			PrintWithRanges(atUse, text);
		}
		if (loop != null)
		{
			text.Append("\t\tExits: ");
			let exitValue = GetSCEVAtScope(s, loop.Parent);
			if (IsLoopInvariant(exitValue, loop))
				exitValue.Print(text);
			else
				text.Append("<<Unknown>>");

			text.Append("\t\tLoopDispositions: { ");
			bool isFirst = true;
			void PrintDisposition(Loop other)
			{
				if (!isFirst)
					text.Append(", ");
				isFirst = false;
				AsmWriter.PrintOperand(other.Header, text, false);
				text.AppendF($": {GetName(GetLoopDisposition(s, other))}");
			}
			for (var outer = loop; outer != null; outer = outer.Parent)
				PrintDisposition(outer);
			// Inner loops depth first.
			let work = scope List<Loop>();
			void AddInner(Loop from)
			{
				for (int i = from.mSubLoops.Count - 1; i >= 0; i--)
					work.Add((Loop)from.mSubLoops[i]);
			}
			AddInner(loop);
			while (!work.IsEmpty)
			{
				let inner = work.PopBack();
				PrintDisposition(inner);
				AddInner(inner);
			}
			text.Append(" }");
		}
		text.Append("\n");
	}

	void PrintLoopStart(Loop loop, String text)
	{
		text.Append("Loop ");
		AsmWriter.PrintOperand(loop.Header, text, false);
		text.Append(": ");
	}

	static void PrintPredicates(List<SCEVPredicate> predicates, String text)
	{
		for (let predicate in predicates)
			predicate.Print(text, 4);
	}

	void PrintExitCounts(Loop loop, List<BasicBlock> exitingBlocks, ExitCountKind kind, StringView name, String text)
	{
		for (let block in exitingBlocks)
		{
			text.AppendF($"  {name}exit count for {block.Name}: ");
			let count = GetExitCount(loop, block, kind);
			PrintWithTypeHint(count, text);
			if (count is SCEVCouldNotCompute)
			{
				// Retry with predicates.
				let predicates = scope List<SCEVPredicate>();
				let predicated = GetPredicatedExitCount(loop, block, predicates, kind);
				if (!(predicated is SCEVCouldNotCompute))
				{
					text.AppendF($"\n  predicated {name}exit count for {block.Name}: ");
					PrintWithTypeHint(predicated, text);
					text.Append("\n   Predicates:\n");
					PrintPredicates(predicates, text);
				}
			}
			text.Append("\n");
		}
	}

	void PrintPredicatedCount(Loop loop, SCEV count, List<SCEVPredicate> predicates, StringView name, String text)
	{
		PrintLoopStart(loop, text);
		if (count is SCEVCouldNotCompute)
			text.AppendF($"Unpredictable predicated {name}backedge-taken count.");
		else
		{
			text.AppendF($"Predicated {name}backedge-taken count is ");
			PrintWithTypeHint(count, text);
		}
		text.Append("\n Predicates:\n");
		PrintPredicates(predicates, text);
	}

	void PrintLoopInfo(Loop loop, String text)
	{
		// Print all inner loops first
		for (let inner in loop.mSubLoops)
			PrintLoopInfo((Loop)inner, text);

		PrintLoopStart(loop, text);
		let exitingBlocks = loop.GetExitingBlocks(.. scope .());
		if (exitingBlocks.Count != 1)
			text.Append("<multiple exits> ");
		let count = GetBackedgeTakenCount(loop);
		if (count is SCEVCouldNotCompute)
			text.Append("Unpredictable backedge-taken count.");
		else
		{
			text.Append("backedge-taken count is ");
			PrintWithTypeHint(count, text);
		}
		text.Append("\n");
		if (exitingBlocks.Count > 1)
			PrintExitCounts(loop, exitingBlocks, .Exact, "", text);

		PrintLoopStart(loop, text);
		let constantMax = GetConstantMaxBackedgeTakenCount(loop);
		if (constantMax is SCEVCouldNotCompute)
			text.Append("Unpredictable constant max backedge-taken count. ");
		else
		{
			text.Append("constant max backedge-taken count is ");
			PrintWithTypeHint(constantMax, text);
			if (IsBackedgeTakenCountMaxOrZero(loop))
				text.Append(", actual taken count either this or zero.");
		}
		text.Append("\n");

		PrintLoopStart(loop, text);
		let symbolicMax = GetSymbolicMaxBackedgeTakenCount(loop);
		if (symbolicMax is SCEVCouldNotCompute)
			text.Append("Unpredictable symbolic max backedge-taken count. ");
		else
		{
			text.Append("symbolic max backedge-taken count is ");
			PrintWithTypeHint(symbolicMax, text);
			if (IsBackedgeTakenCountMaxOrZero(loop))
				text.Append(", actual taken count either this or zero.");
		}
		text.Append("\n");
		if (exitingBlocks.Count > 1)
			PrintExitCounts(loop, exitingBlocks, .SymbolicMaximum, "symbolic max ", text);

		let predicates = scope List<SCEVPredicate>();
		let predicated = GetPredicatedBackedgeTakenCount(loop, predicates);
		if (predicated != count)
			PrintPredicatedCount(loop, predicated, predicates, "", text);
		predicates.Clear();
		let predicatedConstantMax = GetPredicatedConstantMaxBackedgeTakenCount(loop, predicates);
		if (predicatedConstantMax != constantMax)
			PrintPredicatedCount(loop, predicatedConstantMax, predicates, "constant max ", text);
		predicates.Clear();
		let predicatedSymbolicMax = GetPredicatedSymbolicMaxBackedgeTakenCount(loop, predicates);
		if (predicatedSymbolicMax != symbolicMax)
			PrintPredicatedCount(loop, predicatedSymbolicMax, predicates, "symbolic max ", text);

		if (HasLoopInvariantBackedgeTakenCount(loop))
		{
			PrintLoopStart(loop, text);
			text.AppendF($"Trip multiple is {GetSmallConstantTripMultiple(loop)}\n");
		}
	}
}
