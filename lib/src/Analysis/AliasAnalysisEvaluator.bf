// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/AliasAnalysisEvaluator.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Passes;

namespace BeefLLVM.Analysis;

/// aa-eval: asks about all pairs of accesses in a function and counts the answers. Flags tell which answers to print.
class AAEvaluator : FunctionPass
{
	struct Access : IHashable
	{
		public Value mPtr;
		public IRType mType;

		public this(Value ptr, IRType type)
		{
			mPtr = ptr;
			mType = type;
		}

		public static bool operator==(Self a, Self b) => (a.mPtr == b.mPtr) && (a.mType == b.mType);
		public int GetHashCode() => (int)Internal.UnsafeCastToPtr(mPtr) / 16 * 31 + (int)Internal.UnsafeCastToPtr(mType) / 16;
	}

	int mNumFunctions;
	/// By AliasResult.Kind and ModRefInfo.
	int[4] mAliasCounts, mModRefCounts;

	public static readonly StringView[?] cFlags = .("print-all-alias-modref-info", "print-no-aliases", "print-may-aliases", "print-partial-aliases",
		"print-must-aliases", "print-no-modref", "print-ref", "print-mod", "print-modref", "evaluate-aa-metadata");
	static readonly StringView[4] cModRefNames = .("NoModRef", "Just Ref", "Just Mod", "Both ModRef");

	/// Of the current function, prints into mWritten.
	AsmWriter mWriter;
	String mWritten = new .() ~ delete _;

	void Operand(Value value, String text)
	{
		mWritten.Clear();
		mWriter.WriteOperand(value, false);
		text.Append(mWritten);
	}

	void PrintInstruction(Instruction inst, String text)
	{
		mWritten.Clear();
		mWriter.WriteInstruction(inst);
		text.Append(mWritten);
	}

	void PrintPair(AliasResult result, Access a, Access b, String text)
	{
		// In the order of their names.
		var first = a, second = b;
		let isSwapped = Operand(b.mPtr, .. scope .()) <=> Operand(a.mPtr, .. scope .()) < 0;
		if (isSwapped)
			Swap!(first, second);
		void PrintAccess(Access access)
		{
			access.mType.ToString(text);
			if (access.mPtr.mType.AddressSpace != 0)
				text.AppendF(" addrspace({})", access.mPtr.mType.AddressSpace);
			text.Append("* ");
			Operand(access.mPtr, text);
		}
		text.AppendF("  {}:\t", result.Swapped(isSwapped));
		PrintAccess(first);
		text.Append(", ");
		PrintAccess(second);
		text.Append('\n');
	}

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		let aa = analyses.Get<AAResults>(func);
		let layout = func.mModule.mDataLayout;
		mNumFunctions++;
		let accesses = scope SetVector<Access>();
		let calls = scope List<CallBase>();
		let loads = scope List<Instruction>(), stores = scope List<Instruction>();
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				if (let call = inst as CallBase)
					calls.Add(call);
				else if ((inst.mOpcode == .Load) || (inst.mOpcode == .Store))
				{
					let access = (MemoryInst)inst;
					accesses.Add(.(access.Pointer, access.AccessType));
					((inst.mOpcode == .Load) ? loads : stores).Add(inst);
				}
			}
		}

		mWriter = AsmWriter.ForFunction(func, mWritten);
		defer { delete mWriter; }
		let text = scope String();
		let printAll = analyses.HasFlag("print-all-alias-modref-info");
		// By result: no, may, partial, must; none, ref, mod, both.
		bool[4] printAlias = default, printModRef = default;
		bool printAny = printAll;
		for (int i < 4)
		{
			printAlias[i] = printAll || analyses.HasFlag(cFlags[1 + i]);
			printModRef[i] = printAll || analyses.HasFlag(cFlags[5 + i]);
			printAny |= printAlias[i] || printModRef[i];
		}
		if (printAny)
			text.AppendF($"Function: {func.Name}: {accesses.mItems.Count} pointers, {calls.Count} call sites\n");

		LocationSize SizeOf(Access access) => .Precise(layout, access.mType);
		let items = accesses.mItems;
		for (int i < items.Count)
		{
			for (int j < i)
			{
				let result = aa.Alias(.(items[i].mPtr, SizeOf(items[i])), .(items[j].mPtr, SizeOf(items[j])));
				mAliasCounts[(int)result.mKind]++;
				if (printAlias[(int)result.mKind])
					PrintPair(result, items[i], items[j], text);
			}
		}

		if (analyses.HasFlag("evaluate-aa-metadata"))
		{
			void Evaluate(Instruction a, Instruction b)
			{
				let result = aa.Alias(.Get(a), .Get(b));
				mAliasCounts[(int)result.mKind]++;
				if (!printAlias[(int)result.mKind])
					return;
				text.AppendF("  {}: ", result);
				PrintInstruction(a, text);
				text.Append(" <-> ");
				PrintInstruction(b, text);
				text.Append('\n');
			}
			for (let load in loads)
			{
				for (let store in stores)
					Evaluate(load, store);
			}
			for (int i < stores.Count)
			{
				for (int j < i)
					Evaluate(stores[i], stores[j]);
			}
		}

		for (let call in calls)
		{
			for (let access in items)
			{
				let result = aa.GetModRefInfo(call, MemoryLocation(access.mPtr, SizeOf(access)));
				mModRefCounts[(int)result]++;
				if (!printModRef[(int)result])
					continue;
				text.AppendF("  {}:  Ptr: ", cModRefNames[(int)result]);
				access.mType.ToString(text);
				text.Append("* ");
				Operand(access.mPtr, text);
				text.Append("\t<->");
				PrintInstruction(call, text);
				text.Append('\n');
			}
		}
		for (let a in calls)
		{
			for (let b in calls)
			{
				if (a == b)
					continue;
				let result = aa.GetModRefInfo(a, b);
				mModRefCounts[(int)result]++;
				if (!printModRef[(int)result])
					continue;
				text.AppendF("  {}: ", cModRefNames[(int)result]);
				PrintInstruction(a, text);
				text.Append(" <-> ");
				PrintInstruction(b, text);
				text.Append('\n');
			}
		}
		Console.Error.Write(text);
		return .All();
	}

	public ~this()
	{
		if (mNumFunctions == 0)
			return;
		let text = scope String("===== Alias Analysis Evaluator Report =====\n");
		/// Counts in printing order.
		void Report(int[4] counts, StringView[4] names, StringView kind, StringView summary)
		{
			let sum = counts[0] + counts[1] + counts[2] + counts[3];
			if (sum == 0)
			{
				text.AppendF($"  Alias Analysis {summary}\n");
				return;
			}
			text.AppendF($"  {sum} Total {kind} Queries Performed\n");
			for (int i < 4)
				text.AppendF($"  {counts[i]} {names[i]} responses ({counts[i] * 100 / sum}.{counts[i] * 1000 / sum % 10}%)\n");
			text.AppendF("  Alias Analysis Evaluator {} Summary: ", (kind == "Alias") ? "Pointer Alias" : "Mod/Ref");
			for (int i < 4)
				text.AppendF("{}{}%", (i == 0) ? "" : "/", counts[i] * 100 / sum);
			text.Append('\n');
		}
		Report(mAliasCounts, .("no alias", "may alias", "partial alias", "must alias"), "Alias", "Evaluator Summary: No pointers!");
		Report(.(mModRefCounts[0], mModRefCounts[2], mModRefCounts[1], mModRefCounts[3]), .("no mod/ref", "mod", "ref", "mod & ref"), "ModRef",
			"Mod/Ref Evaluator Summary: no mod/ref!");
		Console.Error.Write(text);
	}
}
