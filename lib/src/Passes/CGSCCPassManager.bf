// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/Analysis/CGSCCPassManager.h, llvm/lib/Analysis/CGSCCPassManager.cpp and the printers in
// llvm/lib/Analysis/LazyCallGraph.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;

namespace BeefLLVM.Passes;

typealias CallSCC = LazyCallGraph.SCC;

/// What passes on SCCs tell the pass manager about changes of the call graph.
class CGSCCUpdateResult
{
	/// SCCs to visit.
	public PriorityWorklist<CallSCC> mWorklist = new .() ~ delete _;
	/// Were merged into others.
	public HashSet<CallSCC> mInvalidated = new .() ~ delete _;
	/// The SCC that has the current function, if it is another one now.
	public CallSCC mUpdated;
	/// What is valid for functions of all SCCs.
	public PreservedAnalyses mCrossPreserved = PreservedAnalyses.All() ~ delete _;
	/// Functions to erase at the end.
	public List<IRFunction> mDeadFunctions = new .() ~ delete _;
	/// Indirect calls that may have become direct.
	public WeakValueList mIndirectCalls = new .() ~ delete _;
	/// The same without following replacements.
	public HashSet<Value> mIndirectKeys = new .() ~ delete _;
	/// Pairs of a node and an SCC that the inliner must not inline into each other again.
	public Dictionary<LazyCallGraph.Node, HashSet<CallSCC>> mInlinedEdges = new .() ~ DeleteDictionaryAndValues!(_);

	public void AddIndirectCall(CallBase call)
	{
		if (mIndirectKeys.Add(call))
			mIndirectCalls.Add(call);
	}

	public void ClearIndirectCalls()
	{
		mIndirectKeys.Clear();
		while (!mIndirectCalls.IsEmpty)
			mIndirectCalls.PopBack();
	}
}

abstract class CGSCCPass
{
	/// Returns what is still valid for the functions of the SCC; the caller frees it.
	public abstract PreservedAnalyses Run(CallSCC scc, AnalysisManager analyses, LazyCallGraph graph, CGSCCUpdateResult update);

	public static void Invalidate(CallSCC scc, AnalysisManager analyses, PreservedAnalyses preserved)
	{
		if (preserved.IsAll)
			return;
		for (let node in scc.mNodes)
			analyses.Invalidate(node.mFunc, preserved);
	}
}

class NoOpCGSCCPass : CGSCCPass
{
	public override PreservedAnalyses Run(CallSCC scc, AnalysisManager analyses, LazyCallGraph graph, CGSCCUpdateResult update) => .All();
}

class CGSCCPassManager : CGSCCPass
{
	public List<CGSCCPass> mPasses = new .() ~ DeleteContainerAndItems!(_);

	public override PreservedAnalyses Run(CallSCC scc, AnalysisManager analyses, LazyCallGraph graph, CGSCCUpdateResult update)
	{
		let result = PreservedAnalyses.All();
		var current = scc;
		for (let pass in mPasses)
		{
			let preserved = pass.Run(current, analyses, graph, update);
			defer delete preserved;
			if (update.mUpdated != null)
				current = update.mUpdated;
			result.Intersect(preserved);
			if (update.mInvalidated.Contains(current))
				break;
			Invalidate(current, analyses, preserved);
		}
		update.mCrossPreserved.Intersect(result);
		// What was invalid is gone.
		let changed = result.mIsModuleChanged;
		delete result;
		return .AllFunctions(changed);
	}
}

/// devirt<N>: runs a pass again if it made indirect calls direct.
class DevirtSCCRepeatedPass : CGSCCPass
{
	CGSCCPass mPass ~ delete _;
	int mMaxIterations;

	struct CallCount
	{
		public int mDirect;
		public int mIndirect;
	}

	public this(CGSCCPass pass, int maxIterations)
	{
		mPass = pass;
		mMaxIterations = maxIterations;
	}

	/// Collects the indirect calls and counts all.
	static void Scan(CallSCC scc, CGSCCUpdateResult update, Dictionary<IRFunction, CallCount> counts)
	{
		update.ClearIndirectCalls();
		for (let node in scc.mNodes)
		{
			CallCount count = default;
			for (let block in node.mFunc.Blocks)
			{
				for (let inst in block.Instructions)
				{
					let call = inst as CallBase;
					if (call == null)
						continue;
					if (call.CalledFunction != null)
						count.mDirect++;
					else
					{
						count.mIndirect++;
						update.AddIndirectCall(call);
					}
				}
			}
			counts[node.mFunc] = count;
		}
	}

	public override PreservedAnalyses Run(CallSCC scc, AnalysisManager analyses, LazyCallGraph graph, CGSCCUpdateResult update)
	{
		let result = PreservedAnalyses.All();
		let counts = scope Dictionary<IRFunction, CallCount>();
		Scan(scc, update, counts);
		for (int iteration = 0; ; iteration++)
		{
			let preserved = mPass.Run(scc, analyses, graph, update);
			defer delete preserved;
			result.Intersect(preserved);
			if (update.mInvalidated.Contains(scc))
				break;
			Invalidate(scc, analyses, preserved);
			// The caller goes on with the refined SCC.
			if ((update.mUpdated != null) && (update.mUpdated != scc))
				break;
			bool isDevirtualized = false;
			while (!update.mIndirectCalls.IsEmpty)
				isDevirtualized |= (update.mIndirectCalls.PopBack() as CallBase)?.CalledFunction != null;
			let newCounts = scope Dictionary<IRFunction, CallCount>();
			Scan(scc, update, newCounts);
			for (let entry in newCounts)
			{
				if (counts.TryGetValue(entry.key, let old))
					isDevirtualized |= (old.mIndirect > entry.value.mIndirect) && (old.mDirect < entry.value.mDirect);
			}
			if (!isDevirtualized || (iteration >= mMaxIterations))
				break;
			counts.Clear();
			for (let entry in newCounts)
				counts[entry.key] = entry.value;
		}
		return result;
	}
}

/// Runs a pass on all SCCs, callees first.
class PostOrderCGSCCAdaptor : ModulePass
{
	CGSCCPass mPass ~ delete _;

	public this(CGSCCPass pass)
	{
		mPass = pass;
	}

	public override PreservedAnalyses Run(Module module, AnalysisManager analyses)
	{
		let graph = analyses.GetCallGraph(module);
		let update = scope CGSCCUpdateResult();
		let result = PreservedAnalyses.All();
		graph.BuildRefSCCs();
		var refSCC = graph.GetRefSCCFrom(0);
		while (refSCC != null)
		{
			// The passes may split this one.
			let next = graph.GetNext(refSCC);
			CallSCC lastUpdated = null;
			for (int i = refSCC.mSCCs.Count - 1; i >= 0; i--)
				update.mWorklist.Add(refSCC.mSCCs[i]);
			while (!update.mWorklist.IsEmpty)
			{
				var scc = update.mWorklist.PopBack();
				if (update.mInvalidated.Contains(scc) || (lastUpdated == scc))
					continue;
				CGSCCPass.Invalidate(scc, analyses, update.mCrossPreserved);
				repeat
				{
					lastUpdated = update.mUpdated;
					update.mUpdated = null;
					let preserved = mPass.Run(scc, analyses, graph, update);
					defer delete preserved;
					if (update.mUpdated != null)
						scc = update.mUpdated;
					update.mCrossPreserved.Intersect(preserved);
					result.Intersect(preserved);
					if (update.mInvalidated.Contains(scc))
						break;
					CGSCCPass.Invalidate(scc, analyses, preserved);
				}
				while (update.mUpdated != null);
			}
			for (let set in update.mInlinedEdges.Values)
				delete set;
			update.mInlinedEdges.Clear();
			refSCC = next;
		}
		update.ClearIndirectCalls();
		graph.RemoveDeadFunctions(update.mDeadFunctions);
		for (let func in update.mDeadFunctions)
		{
			analyses.Clear(func);
			module.Erase(func);
		}
		let changed = result.mIsModuleChanged;
		delete result;
		return PreservedAnalyses.AllFunctions(changed).Preserve<LazyCallGraph>();
	}
}

/// Runs a function pass on the functions of an SCC.
class CGSCCToFunctionAdaptor : CGSCCPass
{
	FunctionPass mPass ~ delete _;
	bool mEagerlyInvalidate;
	bool mNoRerun;

	public this(FunctionPass pass, bool eagerlyInvalidate = false, bool noRerun = false)
	{
		mPass = pass;
		mEagerlyInvalidate = eagerlyInvalidate;
		mNoRerun = noRerun;
	}

	public override PreservedAnalyses Run(CallSCC scc, AnalysisManager analyses, LazyCallGraph graph, CGSCCUpdateResult update)
	{
		var current = scc;
		bool changed = false;
		for (let node in scope List<LazyCallGraph.Node>(scc.mNodes.GetEnumerator()))
		{
			// Those split off are visited later.
			if (graph.LookupSCC(node) != current)
				continue;
			let func = node.mFunc;
			if (mNoRerun && (analyses.GetCached<ShouldNotRunFunctionPasses>(func) != null))
				continue;
			changed |= mPass.RunAndInvalidate(func, analyses);
			if (mEagerlyInvalidate)
				analyses.Invalidate(func, .None());
			if (changed)
				current = CallGraphUpdater.Update(graph, current, node, update);
		}
		return .AllFunctions(changed);
	}
}

/// Its presence says that a function went through the whole pipeline and has not changed since.
class ShouldNotRunFunctionPasses : IAnalysis<ShouldNotRunFunctionPasses>
{
	public static bool DependsOnlyOnCFG => false;
	public static bool IsStateless => false;
	public static ShouldNotRunFunctionPasses Run(IRFunction func, AnalysisManager analyses) => new .();
}

/// Fits the call graph to changes of a function.
static class CallGraphUpdater
{
	/// Goes on with the first of SCCs that were split off. The others are visited later. Returns the SCC of the node.
	static CallSCC Incorporate(List<CallSCC> newSCCs, CallSCC scc, CGSCCUpdateResult update)
	{
		if (newSCCs.IsEmpty)
			return scc;
		update.mWorklist.Add(scc);
		for (int i = newSCCs.Count - 1; i >= 1; i--)
			update.mWorklist.Add(newSCCs[i]);
		return newSCCs[0];
	}

	/// Returns the SCC that the node is in now.
	public static CallSCC Update(LazyCallGraph graph, CallSCC initial, LazyCallGraph.Node node, CGSCCUpdateResult update)
	{
		var scc = initial;
		let refSCC = initial.mOuter;
		let func = node.mFunc;
		let work = scope List<Constant>();
		let visited = scope HashSet<Constant>();
		let retained = scope HashSet<LazyCallGraph.Node>();
		let promoted = scope SetVector<LazyCallGraph.Node>();
		let demoted = scope SetVector<LazyCallGraph.Node>();
		let newCalls = scope SetVector<LazyCallGraph.Node>();
		let newRefs = scope SetVector<LazyCallGraph.Node>();
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				let call = inst as CallBase;
				if (call == null)
					continue;
				let callee = call.CalledFunction;
				if (callee == null)
				{
					update.AddIndirectCall(call);
					continue;
				}
				if (!visited.Add(callee) || callee.IsDeclaration)
					continue;
				let target = graph.Lookup(callee);
				let edge = node.Edges.Lookup(target);
				retained.Add(target);
				if (!edge.HasValue)
					newCalls.Add(target);
				else if (!edge.Value.mIsCall)
					promoted.Add(target);
			}
		}
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
				LazyCallGraph.AddConstants(inst, visited, work);
		}
		void VisitReference(IRFunction referee)
		{
			let target = graph.Lookup(referee);
			let edge = node.Edges.Lookup(target);
			retained.Add(target);
			if (!edge.HasValue)
				newRefs.Add(target);
			else if (edge.Value.mIsCall)
				demoted.Add(target);
		}
		LazyCallGraph.VisitReferences(work, visited, scope => VisitReference);

		for (let target in newRefs.mItems)
			refSCC.InsertTrivialRefEdge(node, target);
		for (let target in newCalls.mItems)
			refSCC.InsertTrivialRefEdge(node, target);
		for (let known in graph.mLibFunctions)
		{
			if (!visited.Contains(known))
				VisitReference(known);
		}

		// Edges that are gone are made references first, then those to other RefSCCs are removed. Others stay.
		void Demote(LazyCallGraph.Node target)
		{
			if (scc != graph.LookupSCC(target))
				refSCC.SwitchTrivialInternalEdgeToRef(node, target);
			else
				scc = Incorporate(refSCC.SwitchInternalEdgeToRef(node, target, .. scope .()), scc, update);
		}
		for (let target in node.Edges.GetNodes(false, .. scope .()))
		{
			if (retained.Contains(target))
				continue;
			if (graph.LookupRefSCC(target) != refSCC)
				refSCC.RemoveOutgoingEdge(node, target);
			else if (node.Edges.Lookup(target).Value.mIsCall)
				Demote(target);
		}
		for (let target in demoted.mItems)
		{
			if (graph.LookupRefSCC(target) != refSCC)
				refSCC.SwitchOutgoingEdge(node, target, false);
			else
				Demote(target);
		}

		for (let target in newCalls.mItems)
			promoted.Add(target);
		for (let target in promoted.mItems)
		{
			if (graph.LookupRefSCC(target) != refSCC)
			{
				refSCC.SwitchOutgoingEdge(node, target, true);
				continue;
			}
			let targetSCC = graph.LookupSCC(target);
			let initialIndex = refSCC.mIndices[scc];
			let formedCycle = refSCC.SwitchInternalEdgeToCall(node, target, scope (merged) =>
				{
					for (let item in merged)
						update.mInvalidated.Add(item);
				});
			if (formedCycle)
				scc = targetSCC;
			let newIndex = refSCC.mIndices[scc];
			// SCCs that are before this one now may give better results for it.
			if (initialIndex < newIndex)
			{
				update.mWorklist.Add(scc);
				for (int i = newIndex - 1; i >= initialIndex; i--)
					update.mWorklist.Add(refSCC.mSCCs[i]);
			}
		}
		if (scc != initial)
			update.mUpdated = scc;
		return scc;
	}
}

/// print-lcg: writes the call graph to stderr.
class LazyCallGraphPrinterPass : ModulePass
{
	public override PreservedAnalyses Run(Module module, AnalysisManager analyses)
	{
		let graph = analyses.GetCallGraph(module);
		let text = scope String();
		text.AppendF($"Printing the call graph for module: {module.mIdentifier}\n\n");
		for (let func in module.mFunctions)
		{
			text.AppendF($"  Edges in function: {func.Name}\n");
			for (let edge in graph.Get(func).Edges.mEdges)
			{
				if (edge.IsAlive)
					text.AppendF($"    {edge.mIsCall ? "call" : "ref "} -> {edge.mNode.mFunc.Name}\n");
			}
			text.Append("\n");
		}
		graph.BuildRefSCCs();
		for (let refSCC in graph.mPostOrder)
		{
			text.AppendF($"  RefSCC with {refSCC.mSCCs.Count} call SCCs:\n");
			for (let scc in refSCC.mSCCs)
			{
				text.AppendF($"    SCC with {scc.mNodes.Count} functions:\n");
				for (let node in scc.mNodes)
					text.AppendF($"      {node.mFunc.Name}\n");
			}
			text.Append("\n");
		}
		Console.Error.Write(text);
		return .All();
	}
}
