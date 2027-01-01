// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/CallGraph.cpp, of llvm/include/llvm/ADT/SCCIterator.h and of the callbacks in llvm/lib/IR/AbstractCallSite.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Passes;

namespace BeefLLVM.Analysis;

/// Which functions of a module call which. Unlike LazyCallGraph it knows about calls from and to outside, and passes do not update it.
class CallGraph
{
	public class Node
	{
		/// Null for code outside the module
		public IRFunction mFunc;
		public List<Node> mCalled = new .() ~ delete _;

		public this(IRFunction func) { mFunc = func; }
	}

	Dictionary<IRFunction, Node> mNodes = new .() ~ DeleteDictionaryAndValues!(_);
	/// Calls all functions that may be called from outside.
	Node mExternalCalling = new .(null) ~ delete _;
	/// Stands for any function that is not known.
	Node mCallsExternal = new .(null) ~ delete _;

	public this(Module module)
	{
		for (let func in module.mFunctions)
			Add(func);
	}

	public Node GetNode(IRFunction func)
	{
		if (mNodes.TryAdd(func, ?, let node))
			*node = new .(func);
		return *node;
	}

	void Add(IRFunction func)
	{
		let node = GetNode(func);
		if (!func.mLinkage.IsLocal || IsAddressTaken(func))
			mExternalCalling.mCalled.Add(node);
		if (func.IsDeclaration && !func.HasFnAttribute(.NoCallback))
			node.mCalled.Add(mCallsExternal);
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				let call = inst as CallBase;
				if (call == null)
					continue;
				node.mCalled.Add((call.CalledFunction != null) ? GetNode(call.CalledFunction) : mCallsExternal);
				for (let callback in GetCallbackFunctions(call, .. scope .()))
					node.mCalled.Add(GetNode(callback));
			}
		}
	}

	/// Like IRFunction.HasAddressTaken, except that being called back by a function that says so does not count.
	public static bool IsAddressTaken(IRFunction func)
	{
		if (!func.HasAddressTaken)
			return false;
		for (let use in func.Uses)
		{
			let call = use.mUser as CallBase;
			if (call == null)
			{
				if (!InstCast.IsBitCastOperator(use.mUser) && !InstCast.IsAddrSpaceCastOperator(use.mUser))
					return true;
				for (let user in use.mUser.Users)
				{
					if (!((user is CallBase) && ((CallBase)user).IsAssumeLike))
						return true;
				}
				continue;
			}
			if (call.IsAssumeLike || ((call.mFunctionType == func.FunctionType) && call.IsCallee(use)))
				continue;
			bool isCallback = false;
			for (let index in GetCallbackOperands(call, .. scope .()))
				isCallback |= index == use.OperandIndex;
			if (!isCallback)
				return true;
		}
		return false;
	}

	/// The arguments that the callee may call, according to its metadata
	static void GetCallbackOperands(CallBase call, List<int> operands)
	{
		let callee = call.CalledFunction;
		let callbacks = callee?.GetMetadata((.)MDKind.Callback);
		if (callbacks == null)
			return;
		for (let operand in callbacks.mOperands)
		{
			let index = ((ConstantInt)((ValueAsMetadata)((MDNode)operand).mOperands[0]).Value).ZExtValue;
			if (index < (uint64)call.mNumArgs)
				operands.Add((int)index);
		}
	}

	static void GetCallbackFunctions(CallBase call, List<IRFunction> functions)
	{
		for (let index in GetCallbackOperands(call, .. scope .()))
		{
			if (let func = call.GetOperand(index).StripPointerCasts() as IRFunction)
				functions.Add(func);
		}
	}

	/// The groups of functions that can call each other, those called before their callers. Functions that nothing calls are left out.
	/// Stops when the visitor returns false.
	public void ForEachSCC(delegate void(List<Node> functions, bool hasCycle) visit)
	{
		let numbers = scope Dictionary<Node, int>();
		let finished = scope List<Node>();
		let visiting = scope List<(Node node, int nextChild, int lowest)>();
		int count = 0;
		void Enter(Node node)
		{
			numbers[node] = ++count;
			finished.Add(node);
			visiting.Add((node, 0, count));
		}
		Enter(mExternalCalling);
		let functions = scope List<Node>();
		while (!visiting.IsEmpty)
		{
			var top = ref visiting.Back;
			if (top.nextChild < top.node.mCalled.Count)
			{
				let child = top.node.mCalled[top.nextChild++];
				if (numbers.TryGetValue(child, let number))
					top.lowest = Math.Min(top.lowest, number);
				else
					Enter(child);
				continue;
			}
			let (node, _, lowest) = visiting.PopBack();
			if (!visiting.IsEmpty)
				visiting.Back.lowest = Math.Min(visiting.Back.lowest, lowest);
			if (lowest != numbers[node])
				continue;
			functions.Clear();
			while (true)
			{
				let member = finished.PopBack();
				functions.Add(member);
				numbers[member] = int.MaxValue;
				if (member == node)
					break;
			}
			visit(functions, (functions.Count > 1) || node.mCalled.Contains(node));
		}
	}
}

/// print-callgraph-sccs
class CallGraphSCCsPrinterPass : ModulePass
{
	public override PreservedAnalyses Run(Module module, AnalysisManager analyses)
	{
		let text = scope String("SCCs for the program in PostOrder:");
		int number = 0;
		scope CallGraph(module).ForEachSCC(scope [&] (functions, hasCycle) =>
			{
				text.AppendF($"\nSCC #{++number}: ");
				for (let node in functions)
				{
					if (@node.Index > 0)
						text.Append(", ");
					text.Append((node.mFunc != null) ? node.mFunc.Name : "external node");
				}
				if ((functions.Count == 1) && hasCycle)
					text.Append(" (Has self-loop).");
			});
		text.Append("\n");
		Console.Error.Write(text);
		return .All();
	}
}
