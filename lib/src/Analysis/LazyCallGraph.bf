// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/Analysis/LazyCallGraph.h and the construction in llvm/lib/Analysis/LazyCallGraph.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;

namespace BeefLLVM.Analysis;

/// The functions of a module with bodies and which others they call or refer to. Functions that can call each other form an SCC, and SCCs that
/// can refer to each other form a RefSCC. Both are kept in post-order while passes change the functions.
class LazyCallGraph
{
	public struct Edge
	{
		/// Null once the edge was removed.
		public Node mNode;
		/// Otherwise the function is only referred to.
		public bool mIsCall;

		public this(Node node, bool isCall)
		{
			mNode = node;
			mIsCall = isCall;
		}

		public bool IsAlive => (mNode != null) && !mNode.IsDead;
		public bool IsLiveCall => IsAlive && mIsCall;
	}

	public class EdgeSequence
	{
		public List<Edge> mEdges = new .() ~ delete _;
		public Dictionary<Node, int> mIndices = new .() ~ delete _;

		/// Does nothing if there is an edge to the node.
		public void AddNew(Node node, bool isCall)
		{
			if (mIndices.TryAdd(node, mEdges.Count))
				mEdges.Add(.(node, isCall));
		}

		public Edge? Lookup(Node node) => (mIndices.TryGetValue(node, let index) && mEdges[index].IsAlive) ? mEdges[index] : null;

		public bool IsEmpty
		{
			get
			{
				for (let edge in mEdges)
				{
					if (edge.IsAlive)
						return false;
				}
				return true;
			}
		}

		public void Insert(Node node, bool isCall)
		{
			mIndices.TryAdd(node, mEdges.Count);
			mEdges.Add(.(node, isCall));
		}

		public void SetKind(Node node, bool isCall) { mEdges[mIndices[node]].mIsCall = isCall; }

		public bool Remove(Node node)
		{
			if (!(mIndices.GetAndRemove(node) case .Ok(let entry)))
				return false;
			mEdges[entry.value] = default;
			return true;
		}

		/// The first edge from the index on that is alive, and a call if only these are wanted.
		public int Next(int index, bool onlyCalls)
		{
			var index;
			while ((index < mEdges.Count) && !(onlyCalls ? mEdges[index].IsLiveCall : mEdges[index].IsAlive))
				index++;
			return index;
		}

		/// The functions called, or all referred to. The edges may change meanwhile.
		public void GetNodes(bool onlyCalls, List<Node> nodes)
		{
			for (let edge in mEdges)
			{
				if (onlyCalls ? edge.IsLiveCall : edge.IsAlive)
					nodes.Add(edge.mNode);
			}
		}
	}

	public class Node : IHashable
	{
		public LazyCallGraph mGraph;
		/// Null once the function is gone.
		public IRFunction mFunc;
		/// Used while looking for SCCs: 0 for nodes not seen, -1 for those that are in an SCC.
		public int mDFSNumber;
		public int mLowLink;
		/// Null until they are asked for.
		EdgeSequence mEdges ~ delete _;

		public this(LazyCallGraph graph, IRFunction func)
		{
			mGraph = graph;
			mFunc = func;
		}

		public bool IsDead => mFunc == null;
		public bool IsPopulated => mEdges != null;
		public EdgeSequence Edges => mEdges ?? Populate();
		public void ClearEdges() { DeleteAndNullify!(mEdges); }
		public int GetHashCode() => (int)Internal.UnsafeCastToPtr(this) >> 4;

		/// Looks at the body. Calls come first, then references.
		EdgeSequence Populate()
		{
			mEdges = new .();
			let work = scope List<Constant>();
			let callees = scope HashSet<IRFunction>();
			let visited = scope HashSet<Constant>();
			for (let block in mFunc.Blocks)
			{
				for (let inst in block.Instructions)
				{
					if (let call = inst as CallBase)
					{
						let callee = call.CalledFunction;
						if ((callee != null) && !callee.IsDeclaration && callees.Add(callee))
						{
							visited.Add(callee);
							mEdges.AddNew(mGraph.Get(callee), true);
						}
					}
					AddConstants(inst, visited, work);
				}
			}
			VisitReferences(work, visited, scope (func) => mEdges.AddNew(mGraph.Get(func), false));
			// Any function may come to call these.
			for (let func in mGraph.mLibFunctions)
			{
				if (!visited.Contains(func))
					mEdges.AddNew(mGraph.Get(func), false);
			}
			return mEdges;
		}
	}

	/// Functions that can reach each other by calls.
	public class SCC : IHashable
	{
		public RefSCC mOuter;
		public List<Node> mNodes = new .() ~ delete _;

		public this(RefSCC outer)
		{
			mOuter = outer;
		}

		public int GetHashCode() => (int)Internal.UnsafeCastToPtr(this) >> 4;

		public void Clear()
		{
			mOuter = null;
			mNodes.Clear();
		}
	}

	List<Node> mAllNodes = new .() ~ DeleteContainerAndItems!(_);
	List<SCC> mAllSCCs = new .() ~ DeleteContainerAndItems!(_);
	List<RefSCC> mAllRefSCCs = new .() ~ DeleteContainerAndItems!(_);
	public Dictionary<IRFunction, Node> mNodes = new .() ~ delete _;
	public Dictionary<Node, SCC> mSCCs = new .() ~ delete _;
	/// References from outside.
	public EdgeSequence mEntries = new .() ~ delete _;
	public List<RefSCC> mPostOrder = new .() ~ delete _;
	public Dictionary<RefSCC, int> mRefSCCIndices = new .() ~ delete _;
	/// Defined functions that are known library functions.
	public SetVector<IRFunction> mLibFunctions = new .() ~ delete _;

	public this(Module module, AnalysisManager analyses)
	{
		for (let func in module.mFunctions)
		{
			if (func.IsDeclaration)
				continue;
			if (analyses.Get<TargetLibraryInfo>(func).GetLibFunc(func, ?))
				mLibFunctions.Add(func);
			if (!func.mLinkage.IsLocal)
				mEntries.AddNew(Get(func), false);
		}
		for (let alias in module.mAliases)
		{
			if (alias.mLinkage.IsLocal)
				continue;
			if (let func = alias.Target as IRFunction)
				mEntries.AddNew(Get(func), false);
		}
		let work = scope List<Constant>();
		let visited = scope HashSet<Constant>();
		for (let global in module.mGlobals)
		{
			if (global.HasInitializer && visited.Add(global.Initializer))
				work.Add(global.Initializer);
		}
		VisitReferences(work, visited, scope (func) => mEntries.AddNew(Get(func), false));
	}

	public Node Lookup(IRFunction func) => mNodes.TryGetValue(func, let node) ? node : null;
	public SCC LookupSCC(Node node) => mSCCs.TryGetValue(node, let scc) ? scc : null;
	public RefSCC LookupRefSCC(Node node) => LookupSCC(node)?.mOuter;
	public bool IsLibFunction(IRFunction func) => mLibFunctions.Contains(func);

	public Node Get(IRFunction func)
	{
		if (mNodes.TryAdd(func, ?, var node))
		{
			*node = new .(this, func);
			mAllNodes.Add(*node);
		}
		return *node;
	}

	public SCC CreateSCC(RefSCC outer)
	{
		let scc = new SCC(outer);
		mAllSCCs.Add(scc);
		return scc;
	}

	public RefSCC CreateRefSCC()
	{
		let scc = new RefSCC(this);
		mAllRefSCCs.Add(scc);
		return scc;
	}

	/// Adds operands of an instruction that are constants not seen before.
	public static void AddConstants(Instruction inst, HashSet<Constant> visited, List<Constant> work)
	{
		for (int i < inst.NumOperands)
		{
			let constant = inst.GetOperand(i) as Constant;
			if ((constant != null) && visited.Add(constant))
				work.Add(constant);
		}
	}

	/// Finds the functions with bodies that constants refer to.
	public static void VisitReferences(List<Constant> work, HashSet<Constant> visited, delegate void(IRFunction) found)
	{
		while (!work.IsEmpty)
		{
			let constant = work.PopBack();
			if (let func = constant as IRFunction)
			{
				if (!func.IsDeclaration)
					found(func);
				continue;
			}
			if (constant is BlockAddress)
				continue;
			let user = constant as User;
			if (user == null)
				continue;
			for (int i < user.NumOperands)
			{
				let operand = user.GetOperand(i) as Constant;
				if ((operand != null) && visited.Add(operand))
					work.Add(operand);
			}
		}
	}

	/// Tarjan's algorithm. Calls form with the nodes of each SCC, the one reached last first.
	static void BuildSCCs(List<Node> roots, bool onlyCalls, delegate void(List<Node>) form)
	{
		let stack = scope List<(Node mNode, int mEdge)>();
		let pending = scope List<Node>();
		for (let root in roots)
		{
			if (root.mDFSNumber != 0)
				continue;
			root.mDFSNumber = root.mLowLink = 1;
			int nextNumber = 2;
			stack.Add((root, root.Edges.Next(0, onlyCalls)));
			while (!stack.IsEmpty)
			{
				var (node, edge) = stack.PopBack();
				while (edge < node.Edges.mEdges.Count)
				{
					let child = node.Edges.mEdges[edge].mNode;
					if (child.mDFSNumber == 0)
					{
						stack.Add((node, edge));
						child.mDFSNumber = child.mLowLink = nextNumber++;
						node = child;
						edge = node.Edges.Next(0, onlyCalls);
						continue;
					}
					if (child.mDFSNumber != -1)
						node.mLowLink = Math.Min(node.mLowLink, child.mLowLink);
					edge = node.Edges.Next(edge + 1, onlyCalls);
				}
				pending.Add(node);
				if (node.mLowLink != node.mDFSNumber)
					continue;
				form(PopSCC(pending, node.mDFSNumber, .. scope .()));
			}
		}
	}

	/// Takes the nodes from the root with that number on.
	public static void PopSCC(List<Node> pending, int rootNumber, List<Node> nodes)
	{
		while (!pending.IsEmpty && (pending.Back.mDFSNumber >= rootNumber))
			nodes.Add(pending.PopBack());
	}

	public void AddToSCC(SCC scc, Node node)
	{
		node.mDFSNumber = node.mLowLink = -1;
		scc.mNodes.Add(node);
		mSCCs[node] = scc;
	}

	void BuildSCCs(RefSCC refSCC, List<Node> nodes)
	{
		for (let node in nodes)
			node.mDFSNumber = node.mLowLink = 0;
		BuildSCCs(nodes, true, scope (members) =>
			{
				let scc = CreateSCC(refSCC);
				for (let node in members)
					AddToSCC(scc, node);
				refSCC.mSCCs.Add(scc);
			});
		refSCC.UpdateIndices();
	}

	/// Has to be called before anything asks for SCCs.
	public void BuildRefSCCs()
	{
		if (mEntries.IsEmpty || !mPostOrder.IsEmpty)
			return;
		let roots = mEntries.GetNodes(false, .. scope .());
		BuildSCCs(roots, false, scope (nodes) =>
			{
				let refSCC = CreateRefSCC();
				BuildSCCs(refSCC, scope List<Node>(nodes.GetEnumerator()));
				mRefSCCIndices[refSCC] = mPostOrder.Count;
				mPostOrder.Add(refSCC);
			});
	}

	/// The first RefSCC in post-order from the index on that is not empty, or null.
	public RefSCC GetRefSCCFrom(int index)
	{
		for (int i = index; i < mPostOrder.Count; i++)
		{
			if (!mPostOrder[i].mSCCs.IsEmpty)
				return mPostOrder[i];
		}
		return null;
	}

	public RefSCC GetNext(RefSCC refSCC) => mRefSCCIndices.TryGetValue(refSCC, let index) ? GetRefSCCFrom(index + 1) : null;
}
