// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/LazyValueInfo.cpp
using System;
using System.Collections;
using BeefLLVM.IR;
using BeefLLVM.Passes;

namespace BeefLLVM.Analysis;

extension LazyValueInfo
{
	class Notes : IAsmNotes
	{
		public LazyValueInfo mValues;
		public DominatorTree mTree;
		public AsmWriter mWriter;

		/// Like upstream, writes out whole globals.
		void PrintKnown(ValueLatticeElement known, String text)
		{
			if (let global = known.PrintedGlobal)
			{
				text.Append(known.IsConstant ? "constant<" : "notconstant<");
				mWriter.WriteDefinition(global, text);
				text.Append(">\n");
			}
			else
				text.AppendF($"{known}\n");
		}

		public void OnBlock(BasicBlock block, String text)
		{
			for (let argument in block.mFunc.mArgs)
			{
				let known = mValues.GetValueInBlock(argument, block);
				if (!known.IsUnknown)
				{
					text.AppendF($"; LatticeVal for: '{argument}' is: ");
					PrintKnown(known, text);
				}
			}
		}

		/// Prints the value in blocks that may use it.
		public void OnInstruction(Instruction inst, String text)
		{
			let block = inst.mParent;
			let printed = scope HashSet<BasicBlock>();

			void PrintIn(BasicBlock other)
			{
				if (!printed.Add(other))
					return;
				let known = mValues.GetValueInBlock(inst, other);
				text.Append("; LatticeVal for: '");
				mWriter.WriteNumbered(inst, text);
				text.Append("' in BB: '");
				AsmWriter.PrintOperand(other, text, false);
				text.Append("' is: ");
				PrintKnown(known, text);
			}

			PrintIn(block);
			for (let successor in block.GetSuccessors(.. scope .()))
			{
				if (mTree.Dominates(block, successor))
					PrintIn(successor);
			}
			for (let use in inst.Uses)
			{
				if ((let user = use.mUser as Instruction) && (!(user is PHINode) || mTree.Dominates(block, user.mParent)))
					PrintIn(user.mParent);
			}
		}
	}

	/// Like upstream, prints nothing if nothing asked for a value so far.
	public void Print(IRFunction func, DominatorTree tree, String text)
	{
		if (!mIsUsed)
			return;
		let notes = scope Notes() { mValues = this, mTree = tree, mWriter = AsmWriter.ForFunction(func, null) };
		defer delete notes.mWriter;
		AsmWriter.PrintFunction(func, text, notes);
	}
}

extension ValueLatticeElement
{
	/// The global that the value is or is not
	public GlobalValue PrintedGlobal => ((mKind == .Constant) || (mKind == .NotConstant)) ? mConstant as GlobalValue : null;

	public override void ToString(String text)
	{
		switch (mKind)
		{
		case .Unknown: text.Append("unknown");
		case .Undef: text.Append("undef");
		case .Overdefined: text.Append("overdefined");
		case .NotConstant: text.AppendF($"notconstant<{mConstant}>");
		case .Constant: text.AppendF($"constant<{mConstant}>");
		case .Range, .RangeOrUndef:
			text.Append((mKind == .Range) ? "constantrange<" : "constantrange incl. undef <");
			mRange.Lower.ToString(text, 10, true);
			text.Append(", ");
			mRange.Upper.ToString(text, 10, true);
			text.Append(">");
		}
	}
}

/// print<lazy-value-info>
class LazyValueInfoPrinterPass : FunctionPass
{
	public override bool IsRequired => true;

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		let text = scope String();
		text.AppendF($"LVI for function '{func.Name}':\n");
		analyses.Get<LazyValueInfo>(func).Print(func, analyses.Get<DominatorTree>(func), text);
		Console.Error.Write(text);
		return .All();
	}
}
