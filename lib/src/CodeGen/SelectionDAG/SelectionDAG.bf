// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/CodeGen/SelectionDAG.h and llvm/lib/CodeGen/SelectionDAG/SelectionDAG.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// Is told of changes to a graph while it exists. Create it with scope: they end in the opposite order.
class DAGUpdateListener
{
	public readonly SelectionDAG mDAG;
	public readonly DAGUpdateListener mNext;

	public this(SelectionDAG dag)
	{
		mDAG = dag;
		mNext = dag.mUpdateListeners;
		dag.mUpdateListeners = this;
	}

	public ~this()
	{
		Runtime.Assert(mDAG.mUpdateListeners === this, "listeners of a graph must end in the opposite order");
		mDAG.mUpdateListeners = mNext;
	}

	/// The node goes away. If the other one is set, it takes the place of the node.
	public virtual void NodeDeleted(SDNode node, SDNode replacement)
	{
	}

	/// The operands changed.
	public virtual void NodeUpdated(SDNode node)
	{
	}

	public virtual void NodeInserted(SDNode node)
	{
	}
}

class DAGNodeDeletedListener : DAGUpdateListener
{
	readonly delegate void(SDNode node, SDNode replacement) mCallback;

	/// Does not own the delegate.
	public this(SelectionDAG dag, delegate void(SDNode node, SDNode replacement) callback) : base(dag)
	{
		mCallback = callback;
	}

	public override void NodeDeleted(SDNode node, SDNode replacement) => mCallback(node, replacement);
}

class DAGNodeInsertedListener : DAGUpdateListener
{
	readonly delegate void(SDNode node) mCallback;

	/// Does not own the delegate.
	public this(SelectionDAG dag, delegate void(SDNode node) callback) : base(dag)
	{
		mCallback = callback;
	}

	public override void NodeInserted(SDNode node) => mCallback(node);
}

/// Gives its flags to all nodes that are made without flags while it exists. Create it with scope.
class SDFlagInserter
{
	readonly SelectionDAG mDAG;
	readonly SDFlagInserter mLast;
	public readonly SDNodeFlags mFlags;

	public this(SelectionDAG dag, SDNodeFlags flags)
	{
		mDAG = dag;
		mFlags = flags;
		mLast = dag.mFlagInserter;
		dag.mFlagInserter = this;
	}

	public this(SelectionDAG dag, SDNode node) : this(dag, node.mFlags)
	{
	}

	public ~this()
	{
		mDAG.mFlagInserter = mLast;
	}
}

/// What some nodes carry on to the machine instructions made from them.
struct NodeExtraInfo
{
	public CallSiteInfo mCallSite;
	public MDNode mHeapAllocSite;
	public MDNode mPCSections;
	public MDNode mMMRA;
	public GlobalValue mCalledGlobal;
	public uint32 mCalledGlobalFlags;
	public bool mNoMerge;
}

/// Registers that hold the arguments of a call, for the debugger.
class CallSiteInfo
{
	public List<(Register register, int argument)> mArgRegs = new .() ~ delete _;
	/// Type IDs of an indirect call, for the call graph section.
	public List<uint64> mCalleeTypeIDs = new .() ~ delete _;

	public void SetCalleeTypes(CallBase call)
	{
		let types = call.GetMetadata((.)MDKind.CalleeType);
		if (types == null)
			return;
		for (let type in types.mOperands)
			mCalleeTypeIDs.Add(MCPseudoProbe.GetGUID(((MDString)((MDNode)type).mOperands[1]).mString));
	}
}

enum CombineLevel
{
	case BeforeLegalizeTypes, AfterLegalizeTypes, AfterLegalizeVectorOps, AfterLegalizeDAG;
}

/// What tells nodes from each other. Equal ones are only made once.
struct NodeKey
{
	public int32 mOpcode;
	public uint32 mHash;
	public SDVTList mTypes;
	public Span<SDValue> mOperands;
	/// What is special to some opcodes. Belongs to the graph.
	public List<uint64> mExtra;
}

/// The nodes that machine code for a basic block is selected from.
class SelectionDAG
{
	/// How deep analyses look.
	public const int cMaxRecursionDepth = 6;
	/// How many nodes searches for predecessors look at.
	public const int cHasPredecessorMaxSteps = 8192;

	public readonly TargetLowering mTLI;
	public readonly SelectionDAGTargetInfo mTSI;
	public readonly MachineFunction mMF;
	public readonly Context mContext;
	public readonly DataLayout mDataLayout;
	public readonly CodeGenOptLevel mOptLevel;
	public TargetLibraryInfo mLibInfo;
	public FunctionLoweringInfo mFuncInfo;
	public bool mOptForSize;
	/// Whether types are legalized, so that no node may have another.
	public bool mNewNodesMustHaveLegalTypes;

	BumpAllocator mAlloc ~ delete _;
	SDNode mEntry;
	SDValue mRoot;
	public DAGUpdateListener mUpdateListeners;
	public SDFlagInserter mFlagInserter;

	// All nodes in order.
	SDNode mFirst, mLast;
	int mNodeCount;
	int32 mNextPersistentID;

	// Nodes by what they are.
	SDNode[] mBuckets = new .[1024] ~ delete _;
	int mBucketEntries;
	List<uint64> mKeyExtra = new .() ~ delete _;
	List<uint64> mOtherExtra = new .() ~ delete _;

	// Leaves that have tables of their own.
	SDNode[(int)CondCode.SETCC_INVALID + 1] mCondCodeNodes;
	Dictionary<EVT, SDNode> mTypeNodes = new .() ~ delete _;
	Dictionary<String, ExternalSymbolSDNode> mExternalSymbols = new .() ~ delete _;
	List<ExternalSymbolSDNode> mTargetSymbolNodes = new .() ~ delete _;
	Dictionary<MCSymbol, SDNode> mMCSymbols = new .() ~ delete _;

	Dictionary<SDNode, NodeExtraInfo> mExtraInfo = new .() ~ delete _;

	// Lists of types live as long as the graph.
	BumpAllocator mTypeAlloc = new .() ~ delete _;
	Dictionary<int, List<SDVTList>> mTypeLists = new .() ~ DeleteDictionaryAndValues!(_);

	public this(MachineFunction func, TargetLowering lowering, SelectionDAGTargetInfo targetInfo, CodeGenOptLevel optLevel)
	{
		mMF = func;
		mTLI = lowering;
		mTSI = targetInfo;
		mContext = func.mSource.mModule.mContext;
		mDataLayout = func.mSource.mModule.mDataLayout;
		mOptLevel = optLevel;
		mOptForSize = func.mSource.HasOptSize;
		Clear();
	}

	/// Removes all nodes, for the next basic block.
	public void Clear()
	{
		Runtime.Assert(mUpdateListeners == null, "a listener outlives the graph");
		delete mAlloc;
		mAlloc = new .();
		mAlloc.DestructorHandling = .Ignore;
		for (var bucket in ref mBuckets)
			bucket = null;
		mBucketEntries = 0;
		mCondCodeNodes = .();
		mTypeNodes.Clear();
		mExternalSymbols.Clear();
		mTargetSymbolNodes.Clear();
		mMCSymbols.Clear();
		mExtraInfo.Clear();
		mDbgInfo.Clear();
		ClearAndDeleteItems!(mCallSites);
		mFirst = null;
		mLast = null;
		mNodeCount = 0;
		mNextPersistentID = 0;
		mEntry = new:mAlloc SDNode(ISD.EntryToken, .(), GetVTList(.Other, .Glue));
		InsertNode(mEntry);
		mRoot = .(mEntry, 0);
	}

	/// The start of the chain.
	public SDValue EntryNode => .(mEntry, 0);
	/// The end of the chain. Everything it does not need is dead.
	public SDValue Root => mRoot;
	public void SetRoot(SDValue root)
	{
		Runtime.Assert(root.IsNull || (root.Type == .Other), "the root of a graph must be a chain");
		mRoot = root;
	}

	public SDNode FirstNode => mFirst;
	public SDNode LastNode => mLast;
	public int NodeCount => mNodeCount;
	public BumpAllocator Alloc => mAlloc;
	public IRFunction Source => mMF.mSource;

	// Lists of types

	public SDVTList GetVTList(EVT type)
	{
		EVT[1] types = .(type);
		return GetVTList(Span<EVT>(&types, 1));
	}

	public SDVTList GetVTList(EVT a, EVT b)
	{
		EVT[2] types = .(a, b);
		return GetVTList(Span<EVT>(&types, 2));
	}

	public SDVTList GetVTList(EVT a, EVT b, EVT c)
	{
		EVT[3] types = .(a, b, c);
		return GetVTList(Span<EVT>(&types, 3));
	}

	public SDVTList GetVTList(EVT a, EVT b, EVT c, EVT d)
	{
		EVT[4] types = .(a, b, c, d);
		return GetVTList(Span<EVT>(&types, 4));
	}

	public SDVTList GetVTList(Span<EVT> types)
	{
		int hash = types.Length;
		for (let type in types)
			hash = hash &* 1000003 &+ type.GetHashCode();
		if (!mTypeLists.TryGetValue(hash, var lists))
		{
			lists = new .();
			mTypeLists.Add(hash, lists);
		}
		search: for (let list in lists)
		{
			if (list.Count != types.Length)
				continue;
			for (int i < types.Length)
			{
				if (list.mTypes[i] != types[i])
					continue search;
			}
			return list;
		}
		let copy = new:mTypeAlloc EVT[types.Length]*;
		for (int i < types.Length)
			copy[i] = types[i];
		let list = SDVTList(copy, types.Length);
		lists.Add(list);
		return list;
	}

	// The table of nodes

	static uint32 HashKey(int32 opcode, SDVTList types, Span<SDValue> operands, List<uint64> extra)
	{
		uint64 hash = (uint64)(uint32)opcode &* 0x9E3779B97F4A7C15;
		mixin Mix(var value)
		{
			hash = (hash ^ (uint64)value) &* 0xFF51AFD7ED558CCD;
			hash ^= hash >> 32;
		}
		Mix!((int)(void*)types.mTypes);
		for (let operand in operands)
			Mix!((int)Internal.UnsafeCastToPtr(operand.mNode) &+ operand.mResNo);
		for (let value in extra)
			Mix!(value);
		return (uint32)hash;
	}

	static uint64 Address(Object object) => (uint64)(int)Internal.UnsafeCastToPtr(object);

	/// Whether nodes with this opcode are never found again, since what tells them apart is not part of their key upstream.
	static bool IsAlwaysNew(int32 opcode)
	{
		switch (opcode)
		{
		case ISD.EH_LABEL, ISD.ANNOTATION_LABEL, ISD.DEACTIVATION_SYMBOL, ISD.PSEUDO_PROBE, ISD.ATOMIC_LOAD_FADD, ISD.ATOMIC_LOAD_FSUB, ISD.ATOMIC_LOAD_FMAX, ISD.ATOMIC_LOAD_FMIN,
			ISD.ATOMIC_LOAD_FMAXIMUM, ISD.ATOMIC_LOAD_FMINIMUM, ISD.ATOMIC_LOAD_UINC_WRAP, ISD.ATOMIC_LOAD_UDEC_WRAP, ISD.ATOMIC_LOAD_USUB_COND, ISD.ATOMIC_LOAD_USUB_SAT:
			return true;
		default:
			return false;
		}
	}

	/// What tells this node from others with the same opcode, types and operands.
	static void AddExtra(SDNode node, List<uint64> extra)
	{
		if (let memory = node as MemSDNode)
		{
			extra.Add(memory.mMemoryVT.RawBits);
			extra.Add(memory.RawSubclassData);
			extra.Add((uint64)memory.PointerInfo.mAddressSpace);
			if ((node.mOpcode != ISD.EXPERIMENTAL_VP_STRIDED_LOAD) && (node.mOpcode != ISD.EXPERIMENTAL_VP_STRIDED_STORE))
				extra.Add((uint64)memory.mMMO.mFlags);
			return;
		}
		switch (node.mOpcode)
		{
		case ISD.TargetConstant, ISD.Constant:
			let constant = (ConstantSDNode)node;
			extra.Add(Address(constant.mValue));
			extra.Add(constant.IsOpaque ? 1 : 0);
		case ISD.TargetConstantFP, ISD.ConstantFP:
			extra.Add(Address(((ConstantFPSDNode)node).mValue));
		case ISD.TargetGlobalAddress, ISD.GlobalAddress, ISD.TargetGlobalTLSAddress, ISD.GlobalTLSAddress:
			let address = (GlobalAddressSDNode)node;
			extra.Add(Address(address.mGlobal));
			extra.Add((uint64)address.mOffset);
			extra.Add(address.mTargetFlags);
		case ISD.BasicBlock:
			extra.Add(Address(((BasicBlockSDNode)node).mBlock));
		case ISD.Register:
			extra.Add(((RegisterSDNode)node).mRegister.mID);
		case ISD.RegisterMask:
			extra.Add((uint64)(int)(void*)((RegisterMaskSDNode)node).mMask);
		case ISD.SRCVALUE:
			extra.Add(Address(((SrcValueSDNode)node).mValue));
		case ISD.FrameIndex, ISD.TargetFrameIndex:
			extra.Add((uint64)((FrameIndexSDNode)node).mIndex);
		case ISD.JumpTable, ISD.TargetJumpTable:
			let table = (JumpTableSDNode)node;
			extra.Add((uint64)table.mIndex);
			extra.Add(table.mTargetFlags);
		case ISD.ConstantPool, ISD.TargetConstantPool:
			let pool = (ConstantPoolSDNode)node;
			extra.Add(pool.mAlign);
			extra.Add((uint64)pool.mOffset);
			extra.Add(Address(pool.mValue));
			extra.Add(pool.mTargetFlags);
		case ISD.TargetIndex:
			let index = (TargetIndexSDNode)node;
			extra.Add((uint64)index.mIndex);
			extra.Add((uint64)index.mOffset);
			extra.Add(index.mTargetFlags);
		case ISD.VECTOR_SHUFFLE:
			for (let element in ((ShuffleVectorSDNode)node).Mask)
				extra.Add((uint64)element);
		case ISD.ADDRSPACECAST:
			let cast = (AddrSpaceCastSDNode)node;
			extra.Add((uint64)cast.mSrcAddressSpace);
			extra.Add((uint64)cast.mDestAddressSpace);
		case ISD.TargetBlockAddress, ISD.BlockAddress:
			let blockAddress = (BlockAddressSDNode)node;
			extra.Add(Address(blockAddress.mAddress));
			extra.Add((uint64)blockAddress.mOffset);
			extra.Add(blockAddress.mTargetFlags);
		case ISD.AssertAlign:
			extra.Add(((AssertAlignSDNode)node).mAlign);
		case ISD.MDNODE_SDNODE:
			extra.Add(Address(((MDNodeSDNode)node).mMD));
		default:
		}
	}

	/// The key is good until the next call.
	NodeKey MakeKey(int32 opcode, SDVTList types, Span<SDValue> operands, SDNode extraFrom = null)
	{
		mKeyExtra.Clear();
		if (extraFrom != null)
			AddExtra(extraFrom, mKeyExtra);
		NodeKey key;
		key.mOpcode = opcode;
		key.mTypes = types;
		key.mOperands = operands;
		key.mExtra = mKeyExtra;
		key.mHash = HashKey(opcode, types, operands, mKeyExtra);
		return key;
	}

	bool IsMatch(SDNode node, NodeKey key)
	{
		if ((node.mHash != key.mHash) || (node.mOpcode != key.mOpcode) || !(node.mTypes == key.mTypes) || (node.mNumOperands != key.mOperands.Length))
			return false;
		for (int i < key.mOperands.Length)
		{
			if (node.mOperands[i].mValue != key.mOperands[i])
				return false;
		}
		mOtherExtra.Clear();
		AddExtra(node, mOtherExtra);
		if (mOtherExtra.Count != key.mExtra.Count)
			return false;
		for (int i < mOtherExtra.Count)
		{
			if (mOtherExtra[i] != key.mExtra[i])
				return false;
		}
		return true;
	}

	SDNode FindInMap(NodeKey key)
	{
		if (IsAlwaysNew(key.mOpcode))
			return null;
		for (var node = mBuckets[key.mHash & (mBuckets.Count - 1)]; node != null; node = node.mNextInBucket)
		{
			if (IsMatch(node, key))
				return node;
		}
		return null;
	}

	void InsertIntoMap(SDNode node, uint32 hash)
	{
		Runtime.Assert(!node.mInMap, "the node is in the table already");
		if (mBucketEntries >= mBuckets.Count * 2)
			GrowBuckets();
		node.mHash = hash;
		node.mInMap = true;
		var bucket = ref mBuckets[hash & (mBuckets.Count - 1)];
		node.mNextInBucket = bucket;
		bucket = node;
		mBucketEntries++;
	}

	void GrowBuckets()
	{
		let old = mBuckets;
		mBuckets = new .[old.Count * 2];
		for (var node in old)
		{
			while (node != null)
			{
				let next = node.mNextInBucket;
				var bucket = ref mBuckets[node.mHash & (mBuckets.Count - 1)];
				node.mNextInBucket = bucket;
				bucket = node;
				node = next;
			}
		}
		delete old;
	}

	/// Finds the node for a key. It takes over the place in the source, if that is earlier.
	SDNode FindNode(NodeKey key, SDLoc loc)
	{
		let node = FindInMap(key);
		if (node == null)
			return null;
		switch (node.mOpcode)
		{
		case ISD.Constant, ISD.ConstantFP:
			// Used in several places, so it must not have the line of one of them.
			if (node.mDebugLoc != loc.mDebugLoc)
				node.mDebugLoc = null;
		default:
			// The order goes along only when nodes are selected.
			if ((loc.mIROrder != 0) && (loc.mIROrder < node.mIROrder))
				node.mDebugLoc = loc.mDebugLoc;
		}
		return node;
	}

	/// Whether nodes like this one are always made anew.
	static bool DoNotCSE(SDNode node)
	{
		if ((node.mOpcode == ISD.HANDLENODE) || (node.mOpcode == ISD.EH_LABEL))
			return true;
		for (let type in node.mTypes.Types)
		{
			if (type == .Glue)
				return true;
		}
		return false;
	}

	// Making and removing nodes

	void CreateOperands(SDNode node, Span<SDValue> values)
	{
		Runtime.Assert(values.Length <= uint16.MaxValue, "too many operands");
		if (values.Length != 0)
		{
			node.mOperands = new:mAlloc SDUse[values.Length]*;
			for (int i < values.Length)
			{
				let use = &node.mOperands[i];
				*use = default;
				use.mUser = node;
				use.SetInitial(values[i]);
			}
		}
		node.mNumOperands = (.)values.Length;
	}

	/// Puts a node into the list of all nodes.
	void InsertNode(SDNode node)
	{
		node.mPersistentID = mNextPersistentID++;
		LinkBefore(node, null);
		mNodeCount++;
		for (var listener = mUpdateListeners; listener != null; listener = listener.mNext)
			listener.NodeInserted(node);
	}

	void LinkBefore(SDNode node, SDNode next)
	{
		let prev = (next != null) ? next.mPrevNode : mLast;
		node.mPrevNode = prev;
		node.mNextNode = next;
		if (prev != null)
			prev.mNextNode = node;
		else
			mFirst = node;
		if (next != null)
			next.mPrevNode = node;
		else
			mLast = node;
	}

	void Unlink(SDNode node)
	{
		if (node.mPrevNode != null)
			node.mPrevNode.mNextNode = node.mNextNode;
		else
			mFirst = node.mNextNode;
		if (node.mNextNode != null)
			node.mNextNode.mPrevNode = node.mPrevNode;
		else
			mLast = node.mPrevNode;
	}

	/// Puts a new node into the graph, or returns an equal one that is there already. The new one is then dropped.
	SDNode Intern(SDNode node, Span<SDValue> operands, SDLoc loc)
	{
		let key = MakeKey(node.mOpcode, node.mTypes, operands, node);
		let hash = key.mHash;
		let doCSE = !DoNotCSE(node);
		if (doCSE)
		{
			let existing = FindNode(key, loc);
			if (existing != null)
			{
				if (let memory = existing as MemSDNode)
				{
					let mmo = ((MemSDNode)node).mMMO;
					memory.RefineAlignment(mmo);
					if ((node.mOpcode == ISD.LOAD) || (node.mOpcode == ISD.VP_LOAD) || (node.mOpcode == ISD.ATOMIC_LOAD))
						memory.RefineRanges(mmo);
				}
				return existing;
			}
		}
		CreateOperands(node, operands);
		if (doCSE)
			InsertIntoMap(node, hash);
		InsertNode(node);
		return node;
	}

	/// Returns whether the node was in a table.
	bool RemoveNodeFromCSEMaps(SDNode node)
	{
		switch (node.mOpcode)
		{
		case ISD.HANDLENODE:
			return false;
		case ISD.CONDCODE:
			var slot = ref mCondCodeNodes[(int)((CondCodeSDNode)node).mCondition];
			let wasThere = slot != null;
			slot = null;
			return wasThere;
		case ISD.ExternalSymbol:
			return mExternalSymbols.Remove(((ExternalSymbolSDNode)node).mSymbol);
		case ISD.TargetExternalSymbol:
			let symbol = (ExternalSymbolSDNode)node;
			return mTargetSymbolNodes.Remove(symbol);
		case ISD.MCSymbol:
			return mMCSymbols.Remove(((MCSymbolSDNode)node).mSymbol);
		case ISD.VALUETYPE:
			return mTypeNodes.Remove(((VTSDNode)node).mVT);
		case ISD.DELETED_NODE, ISD.EntryToken:
			Runtime.FatalError("this node cannot be in the table");
		default:
		}
		if (!node.mInMap)
			return false;
		var link = &mBuckets[node.mHash & (mBuckets.Count - 1)];
		while (*link !== node)
			link = &(*link).mNextInBucket;
		*link = node.mNextInBucket;
		node.mNextInBucket = null;
		node.mInMap = false;
		mBucketEntries--;
		return true;
	}

	/// Puts a node back whose operands changed. If there is an equal one now, that takes its place.
	void AddModifiedNodeToCSEMaps(SDNode node)
	{
		if (!DoNotCSE(node))
		{
			let operands = scope SDValue[node.mNumOperands];
			for (int i < operands.Count)
				operands[i] = node.mOperands[i].mValue;
			let key = MakeKey(node.mOpcode, node.mTypes, operands, node);
			let existing = FindInMap(key);
			if (existing == null)
			{
				InsertIntoMap(node, key.mHash);
			}
			else if (existing !== node)
			{
				existing.mFlags &= node.mFlags;
				if (let memory = existing as MemSDNode)
					memory.RefineRanges(((MemSDNode)node).mMMO);
				ReplaceAllUsesWith(node, existing);
				for (var listener = mUpdateListeners; listener != null; listener = listener.mNext)
					listener.NodeDeleted(node, existing);
				DeleteNodeNotInCSEMaps(node);
				return;
			}
		}
		for (var listener = mUpdateListeners; listener != null; listener = listener.mNext)
			listener.NodeUpdated(node);
	}

	void DeallocateNode(SDNode node)
	{
		Unlink(node);
		mDbgInfo.Erase(node);
		mNodeCount--;
		node.mOperands = null;
		node.mNumOperands = 0;
		node.mOpcode = ISD.DELETED_NODE;
		mExtraInfo.Remove(node);
	}

	void DeleteNodeNotInCSEMaps(SDNode node)
	{
		Runtime.Assert(node !== mEntry, "the entry of a graph cannot be deleted");
		Runtime.Assert(node.UseEmpty, "a node that is deleted has uses");
		node.DropOperands();
		DeallocateNode(node);
	}

	/// Deletes a node without uses. Its operands stay, even if they are dead now.
	public void DeleteNode(SDNode node)
	{
		RemoveNodeFromCSEMaps(node);
		DeleteNodeNotInCSEMaps(node);
	}

	/// Deletes all nodes that the root does not need.
	public void RemoveDeadNodes()
	{
		// Keeps the root.
		let handle = scope HandleSDNode(mRoot);
		let dead = scope List<SDNode>();
		for (var node = mFirst; node != null; node = node.mNextNode)
		{
			if (node.UseEmpty)
				dead.Add(node);
		}
		RemoveDeadNodes(dead);
		mRoot = handle.Value;
	}

	/// Deletes the nodes, which must have no uses, and the operands that only they use.
	public void RemoveDeadNodes(List<SDNode> dead)
	{
		while (!dead.IsEmpty)
		{
			let node = dead.PopBack();
			// Replacing nodes may have deleted it.
			if (node.mOpcode == ISD.DELETED_NODE)
				continue;
			for (var listener = mUpdateListeners; listener != null; listener = listener.mNext)
				listener.NodeDeleted(node, null);
			RemoveNodeFromCSEMaps(node);
			for (int i < node.mNumOperands)
			{
				let operand = node.mOperands[i].mValue.mNode;
				node.mOperands[i].Set(.());
				if (operand.UseEmpty)
					dead.Add(operand);
			}
			DeallocateNode(node);
		}
	}

	/// Deletes a node without uses, and operands that only it uses.
	public void RemoveDeadNode(SDNode node)
	{
		let handle = scope HandleSDNode(mRoot);
		RemoveDeadNodes(scope List<SDNode>()..Add(node));
		mRoot = handle.Value;
	}

	// Changing nodes

	/// Looks for a node that equals this one with other operands.
	SDNode FindModifiedNode(SDNode node, Span<SDValue> operands, out bool canInsert, out uint32 hash)
	{
		canInsert = false;
		hash = 0;
		if (DoNotCSE(node))
			return null;
		let key = MakeKey(node.mOpcode, node.mTypes, operands, node);
		hash = key.mHash;
		let existing = FindNode(key, node);
		if (existing != null)
			existing.mFlags &= node.mFlags;
		else
			canInsert = true;
		return existing;
	}

	/// Gives a node other operands. If there is an equal node already, returns that one and leaves this one as it is.
	public SDNode UpdateNodeOperands(SDNode node, params SDValue[] operands) => UpdateNodeOperands(node, (Span<SDValue>)operands);

	public SDNode UpdateNodeOperands(SDNode node, Span<SDValue> operands)
	{
		Runtime.Assert(node.mNumOperands == operands.Length, "an update must not change the number of operands");
		bool isSame = true;
		for (int i < operands.Length)
			isSame &= node.mOperands[i].mValue == operands[i];
		if (isSame)
			return node;
		if (let existing = FindModifiedNode(node, operands, var canInsert, let hash))
			return existing;
		if (canInsert && !RemoveNodeFromCSEMaps(node))
			canInsert = false;
		for (int i < operands.Length)
		{
			if (node.mOperands[i].mValue != operands[i])
				node.mOperands[i].Set(operands[i]);
		}
		if (canInsert)
			InsertIntoMap(node, hash);
		return node;
	}

	/// Turns a node into another one, with an opcode as in SDNode.mOpcode. If there is an equal node already, returns that one and
	/// leaves this one as it is. For a machine opcode the node becomes a MachineSDNode; otherwise its class stays, so that this is only for
	/// opcodes without data of their own.
	public SDNode MorphNodeTo(SDNode node, int32 opcode, SDVTList types, Span<SDValue> operands)
	{
		bool canInsert = false;
		uint32 hash = 0;
		if (types.mTypes[types.Count - 1] != .Glue)
		{
			let key = MakeKey(opcode, types, operands);
			hash = key.mHash;
			if (let existing = FindNode(key, node))
				return UpdateSDLocOnMerge(existing, node);
			canInsert = true;
		}
		if (!RemoveNodeFromCSEMaps(node))
			canInsert = false;

		node.mOpcode = opcode;
		node.mTypes = types;
		// The operands may be among the new ones too, so they are only dropped at the end.
		let unused = scope List<SDNode>();
		for (int i < node.mNumOperands)
		{
			let used = node.mOperands[i].mValue.mNode;
			node.mOperands[i].Set(.());
			if (used.UseEmpty && !unused.Contains(used))
				unused.Add(used);
		}
		node.mMemOperands = default;
		if (node.IsMachineOpcode && !(node is MachineSDNode))
		{
			// Upstream finds out the class from the opcode. Here it is in the header of the object, and a MachineSDNode has no fields of its own.
			Compiler.Assert(typeof(MachineSDNode).InstanceSize == typeof(SDNode).InstanceSize);
			let sample = scope MachineSDNode(opcode, .(), types);
			*(int*)Internal.UnsafeCastToPtr(node) = *(int*)Internal.UnsafeCastToPtr(sample);
		}
		node.mOperands = null;
		node.mNumOperands = 0;
		CreateOperands(node, operands);

		let dead = scope List<SDNode>();
		for (let used in unused)
		{
			if (used.UseEmpty)
				dead.Add(used);
		}
		RemoveDeadNodes(dead);
		if (canInsert)
			InsertIntoMap(node, hash);
		return node;
	}

	/// A node stands for another one now, so it must not have the line of one of them when that would confuse debuggers.
	SDNode UpdateSDLocOnMerge(SDNode node, SDLoc loc)
	{
		if ((node.mDebugLoc != null) && (mOptLevel == .None) && (loc.mDebugLoc != node.mDebugLoc))
			node.mDebugLoc = null;
		node.mIROrder = Math.Min(node.mIROrder, loc.mIROrder);
		return node;
	}

	/// Turns a node into one for a machine instruction, or replaces it with one that exists already.
	public SDNode SelectNodeTo(SDNode node, int opcode, SDVTList types, Span<SDValue> operands)
	{
		let result = MorphNodeTo(node, ~(int32)opcode, types, operands);
		result.mNodeID = -1;
		if (result !== node)
		{
			ReplaceAllUsesWith(node, result);
			RemoveDeadNode(node);
		}
		return result;
	}

	public SDNode SelectNodeTo(SDNode node, int opcode, EVT type, params SDValue[] operands) => SelectNodeTo(node, opcode, GetVTList(type), (Span<SDValue>)operands);
	public SDNode SelectNodeTo(SDNode node, int opcode, EVT a, EVT b, Span<SDValue> operands) => SelectNodeTo(node, opcode, GetVTList(a, b), operands);

	public MachineSDNode GetMachineNode(int opcode, SDLoc loc, SDVTList types, Span<SDValue> operands)
	{
		let doCSE = types.mTypes[types.Count - 1] != .Glue;
		uint32 hash = 0;
		if (doCSE)
		{
			let key = MakeKey(~(int32)opcode, types, operands);
			hash = key.mHash;
			if (let existing = FindNode(key, loc))
				return (MachineSDNode)UpdateSDLocOnMerge(existing, loc);
		}
		let node = new:mAlloc MachineSDNode(~(int32)opcode, loc, types);
		CreateOperands(node, operands);
		if (doCSE)
			InsertIntoMap(node, hash);
		InsertNode(node);
		return node;
	}

	public MachineSDNode GetMachineNode(int opcode, SDLoc loc, EVT type, Span<SDValue> operands) => GetMachineNode(opcode, loc, GetVTList(type), operands);
	public MachineSDNode GetMachineNode(int opcode, SDLoc loc, EVT a, EVT b, Span<SDValue> operands) => GetMachineNode(opcode, loc, GetVTList(a, b), operands);
	public MachineSDNode GetMachineNode(int opcode, SDLoc loc, EVT type, params SDValue[] operands) => GetMachineNode(opcode, loc, GetVTList(type), (Span<SDValue>)operands);
	public MachineSDNode GetMachineNode(int opcode, SDLoc loc, EVT a, EVT b, params SDValue[] operands) => GetMachineNode(opcode, loc, GetVTList(a, b), (Span<SDValue>)operands);
	public MachineSDNode GetMachineNode(int opcode, SDLoc loc, EVT a, EVT b, EVT c, params SDValue[] operands) =>
		GetMachineNode(opcode, loc, GetVTList(a, b, c), (Span<SDValue>)operands);

	public void SetNodeMemRefs(MachineSDNode node, Span<MachineMemOperand> mmos)
	{
		if (mmos.IsEmpty)
		{
			node.mMemOperands = default;
			return;
		}
		let copy = new:mAlloc MachineMemOperand[mmos.Length]*;
		for (int i < mmos.Length)
			copy[i] = mmos[i];
		node.mMemOperands = .(copy, mmos.Length);
	}

	/// An existing node, or null.
	public SDNode GetNodeIfExists(int32 opcode, SDVTList types, Span<SDValue> operands, SDNodeFlags flags, bool allowCommute = false)
	{
		if (types.mTypes[types.Count - 1] == .Glue)
			return null;
		SDNode Lookup(Span<SDValue> lookupOperands)
		{
			let node = FindInMap(MakeKey(opcode, types, lookupOperands));
			if (node != null)
				node.mFlags &= flags;
			return node;
		}
		if (let existing = Lookup(operands))
			return existing;
		if (allowCommute && mTLI.IsCommutativeBinOp(opcode))
		{
			SDValue[2] swapped = .(operands[1], operands[0]);
			return Lookup(.(&swapped, 2));
		}
		return null;
	}

	public SDNode GetNodeIfExists(int32 opcode, SDVTList types, Span<SDValue> operands, bool allowCommute = false) =>
		GetNodeIfExists(opcode, types, operands, mFlagInserter?.mFlags ?? SDNodeFlags.None, allowCommute);

	public bool DoesNodeExist(int32 opcode, SDVTList types, Span<SDValue> operands) =>
		(types.mTypes[types.Count - 1] != .Glue) && (FindNode(MakeKey(opcode, types, operands), .()) != null);

	/// Turns an operation with a chain for the state of the floating point unit into the plain one.
	public SDNode MutateStrictFPToFP(SDNode node)
	{
		let opcode = ISD.GetNonStrictOpcode(node.mOpcode);
		Runtime.Assert(opcode != null, "not a strict floating point operation");
		Runtime.Assert(node.NumValues == 2, "a strict floating point operation must have a chain");
		ReplaceAllUsesOfValueWith(.(node, 1), node[0]);
		let operands = scope SDValue[node.mNumOperands - 1];
		for (int i < operands.Count)
			operands[i] = node[i + 1];
		let result = MorphNodeTo(node, opcode.Value, GetVTList(node.GetType(0)), operands);
		if (result === node)
		{
			result.mNodeID = -1;
		}
		else
		{
			ReplaceAllUsesWith(node, result);
			RemoveDeadNode(node);
		}
		return result;
	}

	// Replacing nodes

	/// Skips uses of nodes that go away while uses are replaced.
	class ReplaceListener : DAGUpdateListener
	{
		public SDUse* mUse;

		public this(SelectionDAG dag, SDUse* use) : base(dag)
		{
			mUse = use;
		}

		public override void NodeDeleted(SDNode node, SDNode replacement)
		{
			while ((mUse != null) && (mUse.mUser === node))
				mUse = mUse.mNext;
		}
	}

	/// Replaces a node with a single result.
	public void ReplaceAllUsesWith(SDValue from, SDValue to)
	{
		Runtime.Assert((from.mNode.NumValues == 1) && (from.mNode !== to.mNode), "bad replacement of a node");
		TransferDbgValues(from, to);
		CopyExtraInfo(from.mNode, to.mNode);
		{
			let listener = scope ReplaceListener(this, from.mNode.mUses);
			while (listener.mUse != null)
			{
				let user = listener.mUse.mUser;
				RemoveNodeFromCSEMaps(user);
				// All uses in one node are usually next to each other.
				repeat
				{
					let use = listener.mUse;
					listener.mUse = use.mNext;
					use.Set(to);
				}
				while ((listener.mUse != null) && (listener.mUse.mUser === user));
				AddModifiedNodeToCSEMaps(user);
			}
		}
		if (from == mRoot)
			SetRoot(to);
	}

	/// Replaces all results of a node with those of the other one.
	public void ReplaceAllUsesWith(SDNode from, SDNode to)
	{
		if (from === to)
			return;
		if (from.HasDebugValue)
		{
			for (int i < from.NumValues)
			{
				if (from.HasAnyUseOfValue(i))
					TransferDbgValues(.(from, i), .(to, i));
			}
		}
		CopyExtraInfo(from, to);
		{
			let listener = scope ReplaceListener(this, from.mUses);
			while (listener.mUse != null)
			{
				let user = listener.mUse.mUser;
				RemoveNodeFromCSEMaps(user);
				repeat
				{
					let use = listener.mUse;
					listener.mUse = use.mNext;
					use.SetNode(to);
				}
				while ((listener.mUse != null) && (listener.mUse.mUser === user));
				AddModifiedNodeToCSEMaps(user);
			}
		}
		if (from === mRoot.mNode)
			SetRoot(.(to, mRoot.mResNo));
	}

	/// Replaces each result of a node with a value.
	public void ReplaceAllUsesWith(SDNode from, Span<SDValue> to)
	{
		if (from.NumValues == 1)
		{
			ReplaceAllUsesWith(SDValue(from, 0), to[0]);
			return;
		}
		for (int i < from.NumValues)
		{
			TransferDbgValues(.(from, i), to[i]);
			CopyExtraInfo(from, to[i].mNode);
		}
		{
			let listener = scope ReplaceListener(this, from.mUses);
			while (listener.mUse != null)
			{
				let user = listener.mUse.mUser;
				RemoveNodeFromCSEMaps(user);
				repeat
				{
					let use = listener.mUse;
					listener.mUse = use.mNext;
					use.Set(to[use.ResNo]);
				}
				while ((listener.mUse != null) && (listener.mUse.mUser === user));
				AddModifiedNodeToCSEMaps(user);
			}
		}
		if (from === mRoot.mNode)
			SetRoot(to[mRoot.mResNo]);
	}

	/// Replaces one result of a node.
	public void ReplaceAllUsesOfValueWith(SDValue from, SDValue to)
	{
		if (from == to)
			return;
		if (from.mNode.NumValues == 1)
		{
			ReplaceAllUsesWith(from, to);
			return;
		}
		TransferDbgValues(from, to);
		CopyExtraInfo(from.mNode, to.mNode);
		{
			let listener = scope ReplaceListener(this, from.mNode.mUses);
			while (listener.mUse != null)
			{
				let user = listener.mUse.mUser;
				bool isRemoved = false;
				repeat
				{
					let use = listener.mUse;
					listener.mUse = use.mNext;
					if (use.ResNo != from.mResNo)
						continue;
					if (!isRemoved)
					{
						RemoveNodeFromCSEMaps(user);
						isRemoved = true;
					}
					use.Set(to);
				}
				while ((listener.mUse != null) && (listener.mUse.mUser === user));
				if (isRemoved)
					AddModifiedNodeToCSEMaps(user);
			}
		}
		if (from == mRoot)
			SetRoot(to);
	}

	struct UseMemo
	{
		public SDNode mUser;
		public int32 mIndex;
		public SDUse* mUse;
	}

	class UseMemoListener : DAGUpdateListener
	{
		readonly List<UseMemo> mUses;

		public this(SelectionDAG dag, List<UseMemo> uses) : base(dag)
		{
			mUses = uses;
		}

		public override void NodeDeleted(SDNode node, SDNode replacement)
		{
			for (var memo in ref mUses)
			{
				if (memo.mUser === node)
					memo.mUser = null;
			}
		}
	}

	/// Replaces several values at once, even if new ones use old ones.
	public void ReplaceAllUsesOfValuesWith(Span<SDValue> from, Span<SDValue> to)
	{
		if (from.Length == 1)
		{
			ReplaceAllUsesOfValueWith(from[0], to[0]);
			return;
		}
		TransferDbgValues(from[0], to[0]);
		CopyExtraInfo(from[0].mNode, to[0].mNode);
		let uses = scope List<UseMemo>();
		for (int i < from.Length)
		{
			for (let use in from[i].mNode.Uses)
			{
				if (use.ResNo == from[i].mResNo)
					uses.Add(.() { mUser = use.mUser, mIndex = (.)i, mUse = use });
			}
		}
		// Uses in the same node come together. The order of the nodes is that of their addresses upstream, thus arbitrary.
		StableSort.Sort(uses, scope (a, b) => a.mUser.mPersistentID <=> b.mUser.mPersistentID);
		let listener = scope UseMemoListener(this, uses);
		for (int index = 0; index < uses.Count;)
		{
			let user = uses[index].mUser;
			if (user == null)
			{
				index++;
				continue;
			}
			RemoveNodeFromCSEMaps(user);
			repeat
			{
				uses[index].mUse.Set(to[uses[index].mIndex]);
				index++;
			}
			while ((index < uses.Count) && (uses[index].mUser === user));
			AddModifiedNodeToCSEMaps(user);
		}
	}

	/// Makes everything that comes after a memory access in the chain also come after the other one.
	public SDValue MakeEquivalentMemoryOrdering(SDValue oldChain, SDValue newChain)
	{
		Runtime.Assert((newChain.mNode is MemSDNode) && (newChain.Type == .Other), "not the chain of a memory access");
		if ((oldChain == newChain) || oldChain.UseEmpty)
			return newChain;
		let token = GetNode(ISD.TokenFactor, oldChain, .Other, oldChain, newChain);
		ReplaceAllUsesOfValueWith(oldChain, token);
		UpdateNodeOperands(token.mNode, oldChain, newChain);
		return token;
	}

	public SDValue MakeEquivalentMemoryOrdering(LoadSDNode oldLoad, SDValue newAccess) => MakeEquivalentMemoryOrdering(SDValue(oldLoad, 1), newAccess.GetValue(1));

	// Order

	/// Sorts all nodes so that operands come first, and numbers them.
	public int AssignTopologicalOrder()
	{
		int32 count = 0;
		// The first node that is not sorted yet. The numbers of those are counts of operands to come.
		var sorted = mFirst;
		mixin Place(SDNode placed)
		{
			placed.mNodeID = count++;
			if (placed === sorted)
			{
				sorted = sorted.mNextNode;
			}
			else
			{
				Unlink(placed);
				LinkBefore(placed, sorted);
			}
		}
		for (var node = mFirst; node != null;)
		{
			let next = node.mNextNode;
			if (node.mNumOperands == 0)
				Place!(node);
			else
				node.mNodeID = node.mNumOperands;
			node = next;
		}
		for (var node = mFirst; node != null; node = node.mNextNode)
		{
			Runtime.Assert(node !== sorted, "there is a cycle in the graph");
			for (var use = node.mUses; use != null; use = use.mNext)
			{
				let user = use.mUser;
				if (user.mNodeID == 1)
					Place!(user);
				else
					user.mNodeID--;
			}
		}
		return count;
	}

	/// All nodes, with operands first. Leaves the graph as it is.
	public void GetTopologicallyOrderedNodes(List<SDNode> nodes)
	{
		nodes.Clear();
		let remaining = scope Dictionary<SDNode, int32>();
		for (var node = mFirst; node != null; node = node.mNextNode)
		{
			if (node.mNumOperands == 0)
				nodes.Add(node);
			else
				remaining[node] = node.mNumOperands;
		}
		for (int i = 0; i < nodes.Count; i++)
		{
			for (let user in nodes[i].Users)
			{
				if (user.mOpcode == ISD.HANDLENODE)
					continue;
				var left = ref remaining[user];
				if (--left == 0)
					nodes.Add(user);
			}
		}
	}

	/// Moves a node before another one, or to the end.
	public void RepositionNode(SDNode before, SDNode node)
	{
		if (before == node)
			return;
		Unlink(node);
		LinkBefore(node, before);
	}

	// What goes along with nodes

	public NodeExtraInfo GetExtraInfo(SDNode node) => mExtraInfo.TryGetValue(node, let info) ? info : default;
	public void SetExtraInfo(SDNode node, NodeExtraInfo info) => mExtraInfo[node] = info;

	/// Gives what goes along with a node to the one that replaces it.
	public void CopyExtraInfo(SDNode from, SDNode to)
	{
		if (!mExtraInfo.TryGetValue(from, let info))
			return;
		if (info.mPCSections == null)
		{
			mExtraInfo[to] = info;
			return;
		}
		// Sections of program counters go to all nodes that are new, i.e. that the old node does not reach.
		let reachable = scope HashSet<SDNode>();
		let worklist = scope List<SDNode>()..Add(from);
		while (!worklist.IsEmpty)
		{
			let node = worklist.PopBack();
			if (!reachable.Add(node))
				continue;
			for (let operand in node.Operands)
				worklist.Add(operand.mNode);
		}
		worklist.Add(to);
		while (!worklist.IsEmpty)
		{
			let node = worklist.PopBack();
			if ((node === mEntry) || !reachable.Add(node))
				continue;
			mExtraInfo[node] = info;
			for (let operand in node.Operands)
				worklist.Add(operand.mNode);
		}
	}
}
