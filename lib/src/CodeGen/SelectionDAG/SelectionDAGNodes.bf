// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/CodeGen/SelectionDAGNodes.h
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

enum MemIndexedMode : uint8
{
	case Unindexed, PreInc, PreDec, PostInc, PostDec;
}

enum MemIndexType : uint8
{
	case SignedScaled, UnsignedScaled;
}

enum LoadExtType : uint8
{
	case NonExtLoad, ExtLoad, SExtLoad, ZExtLoad;
}

/// Types of the results of a node. Lists are unique, so that equal ones have the same address.
struct SDVTList
{
	public EVT* mTypes;
	public int32 mCount;

	public this(EVT* types, int count)
	{
		mTypes = types;
		mCount = (.)count;
	}

	public ref EVT this[int index] => ref mTypes[index];
	public int Count => mCount;
	public Span<EVT> Types => .(mTypes, mCount);
	public static bool operator==(Self a, Self b) => (a.mTypes == b.mTypes) && (a.mCount == b.mCount);
}

/// One of the results of a node.
struct SDValue : IHashable, IEquatable<SDValue>
{
	public SDNode mNode;
	public int32 mResNo;

	public this()
	{
		this = default;
	}

	public this(SDNode node, int resNo)
	{
		mNode = node;
		mResNo = (.)resNo;
	}

	public static bool operator==(Self a, Self b) => (a.mNode === b.mNode) && (a.mResNo == b.mResNo);
	public static bool operator!=(Self a, Self b) => !(a == b);
	public bool Equals(Self other) => this == other;
	public int GetHashCode()
	{
		let address = (int)Internal.UnsafeCastToPtr(mNode);
		return ((address >> 4) ^ (address >> 9)) + mResNo;
	}

	/// Whether there is a node.
	public bool IsValid => mNode != null;
	public bool IsNull => mNode == null;
	/// Another result of the same node.
	public Self GetValue(int resNo) => .(mNode, resNo);
	public EVT Type => mNode.mTypes[mResNo];
	public MVT SimpleType => Type.Simple;
	public int Bits => Type.Bits;
	public int ScalarBits => Type.ScalarBits;
	public int32 Opcode => mNode.mOpcode;
	public int NumOperands => mNode.mNumOperands;
	/// An operand of the node.
	public Self this[int index] => mNode[index];
	public uint64 GetConstantOperand(int index) => mNode.GetConstantOperand(index);
	public APInt GetConstantOperandAPInt(int index) => mNode.GetConstantOperandAPInt(index);
	public bool IsTargetOpcode => mNode.IsTargetOpcode;
	public bool IsMachineOpcode => mNode.IsMachineOpcode;
	public int MachineOpcode => mNode.MachineOpcode;
	public bool IsUndef => mNode.IsUndef;
	public bool IsAnyAdd => mNode.IsAnyAdd;
	public SDNodeFlags Flags => mNode.mFlags;
	/// About this result, not about the node.
	public bool UseEmpty => !mNode.HasAnyUseOfValue(mResNo);
	public bool HasOneUse => mNode.HasNUsesOfValue(1, mResNo);
	/// Whether this chain leads to the other one without passing a node with side effects. Looks only a few nodes far.
	public bool ReachesChainWithoutSideEffects(SDValue target, int depth = 2)
	{
		if (this == target)
			return true;
		if (depth == 0)
			return false;
		// Nothing orders what a token factor combines.
		if (mNode.mOpcode == ISD.TokenFactor)
		{
			if (target.HasOneUse)
			{
				for (let operand in mNode.Operands)
				{
					if (operand == target)
						return true;
				}
			}
			for (let operand in mNode.Operands)
			{
				if (!operand.ReachesChainWithoutSideEffects(target, depth - 1))
					return false;
			}
			return true;
		}
		let load = mNode as LoadSDNode;
		return (load != null) && load.IsUnordered && load.Chain.ReachesChainWithoutSideEffects(target, depth - 1);
	}
	public bool IsOperandOf(SDNode node)
	{
		for (let use in node.Operands)
		{
			if (use == this)
				return true;
		}
		return false;
	}

	public override void ToString(String strBuffer)
	{
		if (mNode == null)
			strBuffer.Append("<null>");
		else
			strBuffer.AppendF($"t{mNode.mPersistentID}:{mResNo}");
	}
}

/// An operand of a node, which is also an entry in the list of uses of the node it names.
struct SDUse
{
	public SDValue mValue;
	public SDNode mUser;
	public SDUse** mPrev;
	public SDUse* mNext;

	public int OperandNo mut => &this - mUser.mOperands;
	public SDNode Node => mValue.mNode;
	public int ResNo => mValue.mResNo;
	public EVT Type => mValue.Type;

	void AddToList(SDUse** list) mut
	{
		mNext = *list;
		if (mNext != null)
			mNext.mPrev = &mNext;
		mPrev = list;
		*list = &this;
	}

	void RemoveFromList() mut
	{
		*mPrev = mNext;
		if (mNext != null)
			mNext.mPrev = mPrev;
	}

	/// The operand must not be in a copy of this struct.
	public void Set(SDValue value) mut
	{
		if (mValue.mNode != null)
			RemoveFromList();
		mValue = value;
		if (value.mNode != null)
			AddToList(&value.mNode.mUses);
	}

	public void SetInitial(SDValue value) mut
	{
		mValue = value;
		AddToList(&value.mNode.mUses);
	}

	/// Another node with the same number of the result.
	public void SetNode(SDNode node) mut => Set(.(node, mValue.mResNo));
}

enum SDNodeFlags : uint32
{
	case None = 0;
	case NoUnsignedWrap = 1 << 0;
	case NoSignedWrap = 1 << 1;
	case Exact = 1 << 2;
	case Disjoint = 1 << 3;
	case NonNeg = 1 << 4;
	case NoNaNs = 1 << 5;
	case NoInfs = 1 << 6;
	case NoSignedZeros = 1 << 7;
	case AllowReciprocal = 1 << 8;
	case AllowContract = 1 << 9;
	case ApproximateFuncs = 1 << 10;
	case AllowReassociation = 1 << 11;
	case NoFPExcept = 1 << 12;
	case Unpredictable = 1 << 13;
	case SameSign = 1 << 14;
	case InBounds = 1 << 15;

	public const Self NoWrap = .NoUnsignedWrap | .NoSignedWrap;
	public const Self PoisonGenerating = .NoUnsignedWrap | .NoSignedWrap | .Exact | .Disjoint | .NonNeg | .NoNaNs | .NoInfs | .SameSign | .InBounds;
	public const Self FastMath = .NoNaNs | .NoInfs | .NoSignedZeros | .AllowReciprocal | .AllowContract | .ApproximateFuncs | .AllowReassociation;

	public bool Has(Self flag) => (this & flag) != 0;
	public Self With(Self flag, bool isSet = true) => isSet ? (this | flag) : (this & ~flag);

	/// The fast-math flags of an instruction.
	public static Self FromFMF(InstFlags flags)
	{
		Self result = .None;
		if (flags.HasFlag(.NoNaNs)) result |= .NoNaNs;
		if (flags.HasFlag(.NoInfs)) result |= .NoInfs;
		if (flags.HasFlag(.NoSignedZeros)) result |= .NoSignedZeros;
		if (flags.HasFlag(.AllowReciprocal)) result |= .AllowReciprocal;
		if (flags.HasFlag(.AllowContract)) result |= .AllowContract;
		if (flags.HasFlag(.ApproxFunc)) result |= .ApproximateFuncs;
		if (flags.HasFlag(.Reassoc)) result |= .AllowReassociation;
		return result;
	}
}

/// Where a node comes from.
struct SDLoc
{
	public MDNode mDebugLoc;
	public int32 mIROrder;

	public this()
	{
		this = default;
	}

	public this(SDNode node)
	{
		mDebugLoc = node.mDebugLoc;
		mIROrder = node.mIROrder;
	}

	public this(SDValue value) : this(value.mNode)
	{
	}

	/// The instruction may be null.
	public this(Instruction inst, int order)
	{
		mDebugLoc = inst?.DebugLoc;
		mIROrder = (.)order;
	}

	public this(MDNode debugLoc, int order)
	{
		mDebugLoc = debugLoc;
		mIROrder = (.)order;
	}

	public static implicit operator Self(SDNode node) => .(node);
	public static implicit operator Self(SDValue value) => .(value.mNode);
}

struct SDUseEnumerator : IEnumerator<SDUse*>, IEnumerable<SDUse*>
{
	SDUse* mCurrent;
	bool mStarted;

	public this(SDUse* first)
	{
		mCurrent = first;
		mStarted = false;
	}

	public Self GetEnumerator() => this;

	public Result<SDUse*> GetNext() mut
	{
		if (mStarted && (mCurrent != null))
			mCurrent = mCurrent.mNext;
		mStarted = true;
		if (mCurrent == null)
			return .Err;
		return mCurrent;
	}
}

struct SDUserEnumerator : IEnumerator<SDNode>, IEnumerable<SDNode>
{
	SDUseEnumerator mUses;

	public this(SDUse* first)
	{
		mUses = .(first);
	}

	public Self GetEnumerator() => this;

	public Result<SDNode> GetNext() mut
	{
		if (mUses.GetNext() case .Ok(let use))
			return use.mUser;
		return .Err;
	}
}

struct SDOperandEnumerator : IEnumerator<SDValue>, IEnumerable<SDValue>
{
	SDNode mNode;
	int mIndex;

	public this(SDNode node)
	{
		mNode = node;
		mIndex = -1;
	}

	public int Index => mIndex;
	public Self GetEnumerator() => this;
	/// Without the first operands.
	public Self Skip(int count)
	{
		var result = this;
		result.mIndex += count;
		return result;
	}

	public Result<SDValue> GetNext() mut
	{
		if (++mIndex >= mNode.mNumOperands)
			return .Err;
		return mNode.mOperands[mIndex].mValue;
	}
}

/// A node of the graph. Lives in the memory of the SelectionDAG, as do its operands.
class SDNode : IHashable
{
	/// Of a machine node, in the memory of the graph. It is here so that any node has room for a MachineSDNode, see SelectionDAG.MorphNodeTo.
	public Span<MachineMemOperand> mMemOperands;
	/// One of ISD, one of the target's, or the complement of the opcode of a machine instruction.
	public int32 mOpcode;
	public SDNodeFlags mFlags;
	/// What subclasses add to the identity of a node, see the c...Bit constants.
	public uint16 mBits;
	public uint16 mNumOperands;
	/// Meaning depends on the phase; -1 at first.
	public int32 mNodeID = -1;
	public int32 mCombinerWorklistIndex = -1;
	/// Position of the instruction the node comes from, for the scheduler.
	public int32 mIROrder;
	public uint32 mCFIType;
	/// Counts nodes in the order they were made, for output.
	public int32 mPersistentID = -1;
	public SDUse* mOperands;
	public SDVTList mTypes;
	public SDUse* mUses;
	public MDNode mDebugLoc;
	/// List of all nodes, see SelectionDAG.
	public SDNode mPrevNode, mNextNode;
	/// Entry in the table of nodes that later equal ones become.
	public uint32 mHash;
	public bool mInMap;
	public SDNode mNextInBucket;

	public const uint16 cHasDebugValueBit = 1 << 0;
	public const uint16 cMemIntrinsicBit = 1 << 1;
	public const uint16 cDivergentBit = 1 << 2;
	public const uint16 cOpaqueBit = 1 << 3;
	public const uint16 cVolatileBit = 1 << 3;
	public const uint16 cNonTemporalBit = 1 << 4;
	public const uint16 cDereferenceableBit = 1 << 5;
	public const uint16 cInvariantBit = 1 << 6;
	/// Of loads and stores, or the index type of gathers and scatters.
	public const int cAddressingModeShift = 7;
	public const int cExtTypeShift = 10;
	public const uint16 cExpandingBit = 1 << 12;
	public const uint16 cTruncatingBit = 1 << 10;
	public const uint16 cCompressingBit = 1 << 11;

	/// Whether SDDbgInfo knows of a debug value that this node is a part of.
	public bool HasDebugValue
	{
		get => (mBits & cHasDebugValueBit) != 0;
		set
		{
			if (value)
				mBits |= cHasDebugValueBit;
			else
				mBits &= (uint16)~(int32)cHasDebugValueBit;
		}
	}

	public this(int32 opcode, SDLoc loc, SDVTList types)
	{
		mOpcode = opcode;
		mTypes = types;
		mIROrder = loc.mIROrder;
		mDebugLoc = loc.mDebugLoc;
	}

	public int GetHashCode() => (int)Internal.UnsafeCastToPtr(this) >> 4;

	public bool HasBit(uint16 bit) => (mBits & bit) != 0;
	public void SetBit(uint16 bit, bool isSet)
	{
		if (isSet)
			mBits |= bit;
		else
			mBits &= (uint16)~(int32)bit;
	}

	public bool IsTargetOpcode => mOpcode >= ISD.BUILTIN_OP_END;
	public bool IsMachineOpcode => mOpcode < 0;
	public int MachineOpcode
	{
		get
		{
			Runtime.Assert(IsMachineOpcode, "not a machine instruction");
			return ~mOpcode;
		}
	}
	public bool IsUndef => (mOpcode == ISD.UNDEF) || (mOpcode == ISD.POISON);
	public bool IsAnyAdd => (mOpcode == ISD.ADD) || (mOpcode == ISD.PTRADD);
	public bool IsMemIntrinsic => HasBit(cMemIntrinsicBit);
	public bool IsStrictFPOpcode => (mOpcode >= 0) && (ISD.GetNonStrictOpcode(mOpcode) != null) || (mOpcode == ISD.STRICT_FSETCC) || (mOpcode == ISD.STRICT_FSETCCS) ||
		(mOpcode == ISD.STRICT_FP16_TO_FP) || (mOpcode == ISD.STRICT_FP_TO_FP16) || (mOpcode == ISD.STRICT_BF16_TO_FP) || (mOpcode == ISD.STRICT_FP_TO_BF16);
	public bool IsAssert => (mOpcode == ISD.AssertAlign) || (mOpcode == ISD.AssertNoFPClass) || (mOpcode == ISD.AssertSext) || (mOpcode == ISD.AssertZext);
	public bool IsVPOpcode => ISD.IsVPOpcode(mOpcode);
	public bool HasPoisonGeneratingFlags => mFlags.Has(.PoisonGenerating);

	// Results

	public int NumValues => mTypes.mCount;
	public EVT GetType(int resNo) => mTypes[resNo];
	public MVT GetSimpleType(int resNo) => mTypes[resNo].Simple;
	public SDValue Value(int resNo = 0) => .(this, resNo);

	// Operands

	public int NumOperands => mNumOperands;
	public SDValue this[int index]
	{
		get
		{
			Runtime.Assert((uint)index < mNumOperands, "a node does not have this operand");
			return mOperands[index].mValue;
		}
	}
	public SDOperandEnumerator Operands => .(this);
	public bool AnyOperand(delegate bool(SDValue) condition)
	{
		for (let operand in Operands)
		{
			if (condition(operand))
				return true;
		}
		return false;
	}
	public bool AllOperands(delegate bool(SDValue) condition)
	{
		for (let operand in Operands)
		{
			if (!condition(operand))
				return false;
		}
		return true;
	}
	/// Fails unless the operand is a constant.
	public uint64 GetConstantOperand(int index) => ((ConstantSDNode)this[index].mNode).ZExtValue;
	public APInt GetConstantOperandAPInt(int index) => ((ConstantSDNode)this[index].mNode).APIntValue;
	public uint64 AsZExtValue => ((ConstantSDNode)this).ZExtValue;
	public APInt AsAPIntValue => ((ConstantSDNode)this).APIntValue;
	/// The bits of a constant.
	public APInt? BitcastToAPInt()
	{
		if (let constant = this as ConstantSDNode)
			return constant.APIntValue;
		if (let constant = this as ConstantFPSDNode)
			return constant.mValue.mValue.mBits;
		return null;
	}

	/// The node that must directly precede this one.
	public SDNode GluedNode => ((mNumOperands != 0) && (this[mNumOperands - 1].Type == MVT.Glue)) ? this[mNumOperands - 1].mNode : null;
	public SDNode GluedUser
	{
		get
		{
			for (let use in Uses)
			{
				if (use.Type == MVT.Glue)
					return use.mUser;
			}
			return null;
		}
	}

	// Uses

	/// Of all results. The current use may only be changed after moving on.
	public SDUseEnumerator Uses => .(mUses);
	/// A node is there once for each use.
	public SDUserEnumerator Users => .(mUses);
	public bool UseEmpty => mUses == null;
	public bool HasOneUse => (mUses != null) && (mUses.mNext == null);
	/// The user, if there is one use.
	public SDNode FirstUser => mUses?.mUser;
	public int UseCount
	{
		get
		{
			int count = 0;
			for (var use = mUses; use != null; use = use.mNext)
				count++;
			return count;
		}
	}

	public bool HasNUsesOfValue(int count, int resNo)
	{
		var count;
		for (var use = mUses; use != null; use = use.mNext)
		{
			if (use.mValue.mResNo == resNo)
			{
				if (count == 0)
					return false;
				count--;
			}
		}
		return count == 0;
	}

	public bool HasAnyUseOfValue(int resNo)
	{
		for (var use = mUses; use != null; use = use.mNext)
		{
			if (use.mValue.mResNo == resNo)
				return true;
		}
		return false;
	}

	/// Whether this is the only node that uses the other one.
	public bool IsOnlyUserOf(SDNode node)
	{
		bool seen = false;
		for (let user in node.Users)
		{
			if (user !== this)
				return false;
			seen = true;
		}
		return seen;
	}

	/// Whether all users of the node are among the nodes, and there are some.
	public static bool AreOnlyUsersOf(Span<SDNode> nodes, SDNode node)
	{
		bool seen = false;
		for (let user in node.Users)
		{
			bool isAmong = false;
			for (let candidate in nodes)
				isAmong |= candidate === user;
			if (!isAmong)
				return false;
			seen = true;
		}
		return seen;
	}

	public bool IsOperandOf(SDNode node)
	{
		for (let operand in node.Operands)
		{
			if (operand.mNode === this)
				return true;
		}
		return false;
	}

	/// Whether the other node comes before this one.
	public bool HasPredecessor(SDNode node)
	{
		let visited = scope HashSet<SDNode>();
		let worklist = scope List<SDNode>();
		worklist.Add(this);
		return HasPredecessorHelper(node, visited, worklist);
	}

	public bool IsPredecessorOf(SDNode node) => node.HasPredecessor(this);

	/// Whether a node comes before one of those in the worklist. Continues a search if called again with the same sets. Gives up with
	/// true after maxSteps nodes, unless that is 0. With topologicalPrune, IDs must be topological; nodes made since have others.
	public static bool HasPredecessorHelper(SDNode node, HashSet<SDNode> visited, List<SDNode> worklist, int maxSteps = 0, bool topologicalPrune = false)
	{
		if (visited.Contains(node))
			return true;
		let deferred = scope List<SDNode>();
		// Invalidated IDs still give a lower bound, see SelectionDAGISel.InvalidateNodeID.
		var id = node.mNodeID;
		if (id < -1)
			id = -(id + 1);
		bool found = false;
		while (!worklist.IsEmpty)
		{
			let next = worklist.PopBack();
			let nextID = next.mNodeID;
			if (topologicalPrune && (next.mOpcode != ISD.TokenFactor) && (id > 0) && (nextID > 0) && (nextID < id))
			{
				deferred.Add(next);
				continue;
			}
			for (int i < next.mNumOperands)
			{
				let operand = next.mOperands[i].mValue.mNode;
				if (visited.Add(operand))
					worklist.Add(operand);
				found |= operand === node;
			}
			if (found || ((maxSteps != 0) && (visited.Count >= maxSteps)))
				break;
		}
		worklist.AddRange(deferred);
		return found || ((maxSteps != 0) && (visited.Count >= maxSteps));
	}

	/// Takes the node out of the uses of its operands.
	public void DropOperands()
	{
		for (int i < mNumOperands)
			mOperands[i].Set(.());
	}

	public void AddUse(SDUse* use) => use.[Friend]AddToList(&mUses);
}

/// Keeps a value alive, and up to date when it is replaced, while nothing in the graph uses it.
/// Create it with scope or delete it before the graph is.
class HandleSDNode : SDNode
{
	SDUse mOperand;

	public this(SDValue value) : base(ISD.HANDLENODE, .(), .(&sOther, 1))
	{
		mOperand = default;
		mOperand.mUser = this;
		mOperand.SetInitial(value);
		mNumOperands = 1;
		mOperands = &mOperand;
	}

	static EVT sOther = .Other;

	public ~this()
	{
		DropOperands();
	}

	public new SDValue Value => mOperand.mValue;
}

class AddrSpaceCastSDNode : SDNode
{
	public readonly int32 mSrcAddressSpace;
	public readonly int32 mDestAddressSpace;

	public this(SDLoc loc, SDVTList types, int srcAddressSpace, int destAddressSpace) : base(ISD.ADDRSPACECAST, loc, types)
	{
		mSrcAddressSpace = (.)srcAddressSpace;
		mDestAddressSpace = (.)destAddressSpace;
	}
}

/// A node that accesses memory.
class MemSDNode : SDNode
{
	public readonly EVT mMemoryVT;
	public MachineMemOperand mMMO;

	public this(int32 opcode, SDLoc loc, SDVTList types, EVT memoryVT, MachineMemOperand mmo) : base(opcode, loc, types)
	{
		mMemoryVT = memoryVT;
		mMMO = mmo;
		SetBit(cVolatileBit, mmo.IsVolatile);
		SetBit(cNonTemporalBit, mmo.IsNonTemporal);
		SetBit(cDereferenceableBit, mmo.IsDereferenceable);
		SetBit(cInvariantBit, mmo.IsInvariant);
	}

	/// The bits that belong to the identity of the node.
	public uint16 RawSubclassData => mBits & (uint16)~(int32)(cHasDebugValueBit | cDivergentBit);

	public bool ReadsMemory => mMMO.IsLoad;
	public bool WritesMemory => mMMO.IsStore;
	public uint64 BaseAlign => mMMO.mBaseAlign;
	public uint64 Align => mMMO.Align;
	public bool IsVolatile => HasBit(cVolatileBit);
	public bool IsNonTemporal => HasBit(cNonTemporalBit);
	public bool IsDereferenceable => HasBit(cDereferenceableBit);
	public bool IsInvariant => HasBit(cInvariantBit);
	public bool IsAtomic => mMMO.IsAtomic;
	public bool IsUnordered => mMMO.IsUnordered;
	/// Neither atomic nor volatile.
	public bool IsSimple => !IsAtomic && !IsVolatile;
	public int64 SrcValueOffset => mMMO.Offset;
	public AAMDNodes AAInfo => mMMO.mAAInfo;
	public MDNode Ranges => mMMO.mRanges;
	public MachinePointerInfo PointerInfo => mMMO.mPointer;
	public int AddressSpace => mMMO.AddressSpace;

	public void RefineAlignment(MachineMemOperand mmo) => mMMO.RefineAlignment(mmo);
	public void RefineRanges(MachineMemOperand mmo)
	{
		if ((mMMO.mRanges != null) && (mMMO.mRanges != mmo.mRanges))
			mMMO.mRanges = null;
	}

	public SDValue Chain => this[0];
	public SDValue BasePtr
	{
		get
		{
			switch (mOpcode)
			{
			case ISD.STORE, ISD.ATOMIC_STORE, ISD.VP_STORE, ISD.MSTORE, ISD.VP_SCATTER, ISD.EXPERIMENTAL_VP_STRIDED_STORE: return this[2];
			case ISD.MGATHER, ISD.MSCATTER, ISD.EXPERIMENTAL_VECTOR_HISTOGRAM: return this[3];
			default: return this[1];
			}
		}
	}

	protected int Extra(int shift, int bits) => (mBits >> shift) & ((1 << bits) - 1);
	protected void SetExtra(int shift, int value) => mBits |= (uint16)(value << shift);
}

class AtomicSDNode : MemSDNode
{
	public this(int32 opcode, SDLoc loc, SDVTList types, EVT memoryVT, MachineMemOperand mmo, LoadExtType extType) : base(opcode, loc, types, memoryVT, mmo)
	{
		SetExtra(cExtTypeShift, (int)extType);
	}

	/// Of ATOMIC_LOAD.
	public LoadExtType ExtensionType => (.)Extra(cExtTypeShift, 2);
	public SDValue Val => this[(mOpcode == ISD.ATOMIC_STORE) ? 1 : 2];
	public bool IsCompareAndSwap => (mOpcode == ISD.ATOMIC_CMP_SWAP) || (mOpcode == ISD.ATOMIC_CMP_SWAP_WITH_SUCCESS);
}

/// An intrinsic, or a node of the target, that accesses memory.
class MemIntrinsicSDNode : MemSDNode
{
	public this(int32 opcode, SDLoc loc, SDVTList types, EVT memoryVT, MachineMemOperand mmo) : base(opcode, loc, types, memoryVT, mmo)
	{
		mBits |= cMemIntrinsicBit;
	}
}

class ShuffleVectorSDNode : SDNode
{
	readonly int32* mMask;

	public this(SDVTList types, SDLoc loc, int32* mask) : base(ISD.VECTOR_SHUFFLE, loc, types)
	{
		mMask = mask;
	}

	/// Elements of the two operands one after the other, or negative numbers for any value.
	public Span<int32> Mask => .(mMask, mTypes[0].Count);
	public int GetMaskElt(int index) => Mask[index];
	public bool IsSplat => IsSplatMask(Mask);
	public int SplatIndex => GetSplatMaskIndex(Mask);

	/// Whether all elements that matter are the same.
	public static bool IsSplatMask(Span<int32> mask)
	{
		int32 splat = -1;
		for (let element in mask)
		{
			if (element < 0)
				continue;
			if ((splat >= 0) && (element != splat))
				return false;
			splat = element;
		}
		return true;
	}

	public static int GetSplatMaskIndex(Span<int32> mask)
	{
		for (let element in mask)
		{
			if (element >= 0)
				return element;
		}
		return 0;
	}

	/// The mask for swapped operands.
	public static void CommuteMask(Span<int32> mask)
	{
		let count = (int32)mask.Length;
		for (var element in ref mask)
		{
			if (element >= 0)
				element += (element < count) ? count : -count;
		}
	}
}

class ConstantSDNode : SDNode
{
	public readonly ConstantInt mValue;

	public this(bool isTarget, bool isOpaque, ConstantInt value, SDVTList types) : base(isTarget ? ISD.TargetConstant : ISD.Constant, .(), types)
	{
		mValue = value;
		SetBit(cOpaqueBit, isOpaque);
	}

	public APInt APIntValue => mValue.mValue;
	public uint64 ZExtValue => mValue.ZExtValue;
	public int64 SExtValue => mValue.SExtValue;
	public uint64 GetLimitedValue(uint64 limit = uint64.MaxValue) => mValue.mValue.LimitedValue(limit);
	public bool IsOne => mValue.mValue.IsOne;
	public bool IsZero => mValue.mValue.IsZero;
	public bool IsAllOnes => mValue.mValue.IsAllOnes;
	public bool IsMaxSignedValue => mValue.mValue.IsSignedMax;
	public bool IsMinSignedValue => mValue.mValue.IsSignedMin;
	/// Made on purpose, and not to be folded into other constants.
	public bool IsOpaque => HasBit(cOpaqueBit);
}

class ConstantFPSDNode : SDNode
{
	public readonly ConstantFP mValue;

	public this(bool isTarget, ConstantFP value, SDVTList types) : base(isTarget ? ISD.TargetConstantFP : ISD.ConstantFP, .(), types)
	{
		mValue = value;
	}

	public APFloat APFValue => mValue.mValue;
	public bool IsZero => APFValue.IsZero;
	public bool IsNaN => APFValue.IsNaN;
	public bool IsInfinity => APFValue.IsInfinity;
	public bool IsNegative => APFValue.IsNegative;
	public bool IsExactlyValue(double value) => APFValue.IsExactlyValue(value);
	public bool IsExactlyValue(APFloat value) => APFValue == value;
	/// Whether nothing is lost by converting the value to the type.
	public static bool IsValueValidForType(EVT type, APFloat value) => value.Convert(type.FloatKind).Convert(value.mKind) == value;
}

class BuildVectorSDNode : SDNode
{
	public this(SDLoc loc, SDVTList types) : base(ISD.BUILD_VECTOR, loc, types)
	{
	}

	/// Whether the vector is a constant that repeats every splatBits bits, at least minSplatBits. Bits set in splatUndef are free.
	public bool IsConstantSplat(out APInt splatValue, out APInt splatUndef, out int splatBits, out bool hasAnyUndefs, int minSplatBits = 0, bool isBigEndian = false)
	{
		var width = mTypes[0].Bits;
		splatValue = APInt(width, 0);
		splatUndef = APInt(width, 0);
		splatBits = 0;
		hasAnyUndefs = false;
		if (minSplatBits > width)
			return false;
		let elementBits = mTypes[0].ScalarBits;
		for (int j < mNumOperands)
		{
			let operand = this[isBigEndian ? mNumOperands - 1 - j : j];
			let position = j * elementBits;
			if (operand.IsUndef)
				splatUndef = splatUndef | APInt.BitsSet(width, position, position + elementBits);
			else if (let bits = operand.mNode.BitcastToAPInt())
				splatValue = splatValue.Insert(bits.ZExtOrTrunc(elementBits), position);
			else
				return false;
		}
		hasAnyUndefs = !splatUndef.IsZero;
		// Halve it while both halves are the same.
		while ((width > 8) && (width % 2 == 0))
		{
			let half = width / 2;
			let highValue = splatValue.Extract(half, half);
			let lowValue = splatValue.Extract(half, 0);
			let highUndef = splatUndef.Extract(half, half);
			let lowUndef = splatUndef.Extract(half, 0);
			if (((highValue & ~lowUndef) != (lowValue & ~highUndef)) || (minSplatBits > half))
				break;
			splatValue = highValue | lowValue;
			splatUndef = highUndef & lowUndef;
			width = half;
		}
		splatBits = width;
		return true;
	}

	static void ResetFlags(List<bool> flags, int count)
	{
		if (flags == null)
			return;
		flags.Clear();
		for (int i < count)
			flags.Add(false);
	}

	/// The value that all demanded elements have that are not undefined, or an undefined one if there is none. Null if they differ.
	public SDValue GetSplatValue(APInt demanded, List<bool> undefs = null)
	{
		ResetFlags(undefs, mNumOperands);
		if (demanded.IsZero)
			return .();
		SDValue result = .();
		for (int i < mNumOperands)
		{
			if (!demanded[i])
				continue;
			let operand = this[i];
			if (operand.IsUndef)
			{
				if (undefs != null)
					undefs[i] = true;
			}
			else if (result.IsNull)
				result = operand;
			else if (result != operand)
				return .();
		}
		return result.IsNull ? this[demanded.CountTrailingZeros()] : result;
	}
	public SDValue GetSplatValue(List<bool> undefs = null) => GetSplatValue(APInt.AllOnes(mNumOperands), undefs);
	public ConstantSDNode GetConstantSplatNode(APInt demanded, List<bool> undefs = null) => GetSplatValue(demanded, undefs).mNode as ConstantSDNode;
	public ConstantSDNode GetConstantSplatNode(List<bool> undefs = null) => GetSplatValue(undefs).mNode as ConstantSDNode;
	public ConstantFPSDNode GetConstantFPSplatNode(APInt demanded, List<bool> undefs = null) => GetSplatValue(demanded, undefs).mNode as ConstantFPSDNode;
	public ConstantFPSDNode GetConstantFPSplatNode(List<bool> undefs = null) => GetSplatValue(undefs).mNode as ConstantFPSDNode;

	/// The shortest sequence of elements that repeats, if it is shorter than the vector. Its length is a power of 2.
	public bool GetRepeatedSequence(APInt demanded, List<SDValue> sequence, List<bool> undefs = null)
	{
		let count = (int)mNumOperands;
		sequence.Clear();
		ResetFlags(undefs, count);
		if (demanded.IsZero || (count < 2) || ((count & (count - 1)) != 0))
			return false;
		if (undefs != null)
		{
			for (int i < count)
				undefs[i] = demanded[i] && this[i].IsUndef;
		}
		for (int length = 1; length < count; length *= 2)
		{
			for (int i < length)
				sequence.Add(.());
			for (int i < count)
			{
				if (!demanded[i])
					continue;
				var slot = ref sequence[i % length];
				let operand = this[i];
				if (operand.IsUndef)
				{
					if (slot.IsNull)
						slot = operand;
					continue;
				}
				if (slot.IsValid && !slot.IsUndef && (slot != operand))
				{
					sequence.Clear();
					break;
				}
				slot = operand;
			}
			if (!sequence.IsEmpty)
				return true;
		}
		return false;
	}
	public bool GetRepeatedSequence(List<SDValue> sequence, List<bool> undefs = null) => GetRepeatedSequence(APInt.AllOnes(mNumOperands), sequence, undefs);

	/// The logarithm of a splat of a floating point number that is a power of 2 and an integer of the width. Otherwise -1.
	public int GetConstantFPSplatPow2ToLog2Int(List<bool> undefs, int width)
	{
		let constant = GetSplatValue(undefs).mNode as ConstantFPSDNode;
		if (constant == null)
			return -1;
		let value = constant.APFValue;
		if (!(value.ToInt(width, false) case .Ok(let result)) || !result.IsPowerOf2 || (value.RoundToIntegral(.TowardZero) != value))
			return -1;
		return result.LogBase2;
	}

	public bool IsConstant
	{
		get
		{
			for (let operand in Operands)
			{
				if (!operand.IsUndef && (operand.Opcode != ISD.Constant) && (operand.Opcode != ISD.ConstantFP))
					return false;
			}
			return true;
		}
	}

	/// The bits of a constant vector, as elements of another width.
	public bool GetConstantRawBits(bool isLittleEndian, int elementBits, List<APInt> elements, List<bool> undefs)
	{
		if (!IsConstant)
			return false;
		let sourceBits = mTypes[0].ScalarBits;
		let source = scope List<APInt>();
		let sourceUndefs = scope List<bool>();
		for (let operand in Operands)
		{
			sourceUndefs.Add(operand.IsUndef);
			source.Add(operand.IsUndef ? APInt(sourceBits, 0) : operand.mNode.BitcastToAPInt().Value.ZExtOrTrunc(sourceBits));
		}
		RecastRawBits(isLittleEndian, elementBits, elements, source, undefs, sourceUndefs);
		return true;
	}

	/// An element is undefined if all bits are.
	public static void RecastRawBits(bool isLittleEndian, int elementBits, List<APInt> elements, List<APInt> source, List<bool> undefs, List<bool> sourceUndefs)
	{
		let sourceBits = source[0].Width;
		let count = source.Count * sourceBits / elementBits;
		Runtime.Assert(source.Count * sourceBits % elementBits == 0, "the vector cannot be split into elements of this width");
		elements.Clear();
		undefs.Clear();
		if (sourceBits <= elementBits)
		{
			let scale = elementBits / sourceBits;
			for (int i < count)
			{
				var bits = APInt(elementBits, 0);
				bool isUndef = true;
				for (int j < scale)
				{
					let index = i * scale + (isLittleEndian ? j : scale - j - 1);
					if (sourceUndefs[index])
						continue;
					isUndef = false;
					bits = bits.Insert(source[index], j * sourceBits);
				}
				elements.Add(bits);
				undefs.Add(isUndef);
			}
			return;
		}
		let scale = sourceBits / elementBits;
		for (int i < source.Count)
		{
			for (int j < scale)
			{
				let part = isLittleEndian ? j : scale - j - 1;
				elements.Add(sourceUndefs[i] ? APInt(elementBits, 0) : source[i].Extract(elementBits, part * elementBits));
				undefs.Add(sourceUndefs[i]);
			}
		}
	}

	/// start, start + stride, start + 2 * stride ... with a stride that is not zero.
	public bool IsConstantSequence(out APInt start, out APInt stride)
	{
		start = stride = APInt(1, 0);
		if (mNumOperands < 2)
			return false;
		for (let operand in Operands)
		{
			if (!(operand.mNode is ConstantSDNode))
				return false;
		}
		let width = mTypes[0].ScalarBits;
		start = GetConstantOperandAPInt(0).Trunc(width);
		stride = GetConstantOperandAPInt(1).Trunc(width) - start;
		if (stride.IsZero)
			return false;
		for (int i = 2; i < mNumOperands; i++)
		{
			if (GetConstantOperandAPInt(i).Trunc(width) != start + stride * APInt(width, (uint64)i))
				return false;
		}
		return true;
	}
}

class GlobalAddressSDNode : SDNode
{
	public readonly GlobalValue mGlobal;
	public readonly int64 mOffset;
	public readonly uint32 mTargetFlags;

	public this(int32 opcode, SDLoc loc, GlobalValue global, SDVTList types, int64 offset, uint32 targetFlags) : base(opcode, loc, types)
	{
		mGlobal = global;
		mOffset = offset;
		mTargetFlags = targetFlags;
	}

	public int AddressSpace => mGlobal.mType.AddressSpace;
}

class DeactivationSymbolSDNode : SDNode
{
	public readonly GlobalValue mGlobal;

	public this(GlobalValue global, SDVTList types) : base(ISD.DEACTIVATION_SYMBOL, .(), types)
	{
		mGlobal = global;
	}
}

class FrameIndexSDNode : SDNode
{
	public readonly int32 mIndex;

	public this(int index, SDVTList types, bool isTarget) : base(isTarget ? ISD.TargetFrameIndex : ISD.FrameIndex, .(), types)
	{
		mIndex = (.)index;
	}
}

class LifetimeSDNode : SDNode
{
	public this(int32 opcode, SDLoc loc, SDVTList types) : base(opcode, loc, types)
	{
	}

	public int FrameIndex => ((FrameIndexSDNode)this[1].mNode).mIndex;
}

class PseudoProbeSDNode : SDNode
{
	public readonly uint64 mGuid;
	public readonly uint64 mIndex;
	public readonly uint32 mAttributes;

	public this(SDLoc loc, SDVTList types, uint64 guid, uint64 index, uint32 attributes) : base(ISD.PSEUDO_PROBE, loc, types)
	{
		mGuid = guid;
		mIndex = index;
		mAttributes = attributes;
	}
}

class JumpTableSDNode : SDNode
{
	public readonly int32 mIndex;
	public readonly uint32 mTargetFlags;

	public this(int index, SDVTList types, bool isTarget, uint32 targetFlags) : base(isTarget ? ISD.TargetJumpTable : ISD.JumpTable, .(), types)
	{
		mIndex = (.)index;
		mTargetFlags = targetFlags;
	}
}

class ConstantPoolSDNode : SDNode
{
	public readonly Constant mValue;
	public readonly int32 mOffset;
	public readonly uint64 mAlign;
	public readonly uint32 mTargetFlags;

	public this(bool isTarget, Constant value, SDVTList types, int offset, uint64 alignment, uint32 targetFlags) :
		base(isTarget ? ISD.TargetConstantPool : ISD.ConstantPool, .(), types)
	{
		mValue = value;
		mOffset = (.)offset;
		mAlign = alignment;
		mTargetFlags = targetFlags;
	}
}

class TargetIndexSDNode : SDNode
{
	public readonly int32 mIndex;
	public readonly int64 mOffset;
	public readonly uint32 mTargetFlags;

	public this(int index, SDVTList types, int64 offset, uint32 targetFlags) : base(ISD.TargetIndex, .(), types)
	{
		mIndex = (.)index;
		mOffset = offset;
		mTargetFlags = targetFlags;
	}
}

class BasicBlockSDNode : SDNode
{
	public readonly MachineBasicBlock mBlock;

	public this(MachineBasicBlock block, SDVTList types) : base(ISD.BasicBlock, .(), types)
	{
		mBlock = block;
	}
}

/// Holds a value of IR, for alias analysis.
class SrcValueSDNode : SDNode
{
	public readonly Value mValue;

	public this(Value value, SDVTList types) : base(ISD.SRCVALUE, .(), types)
	{
		mValue = value;
	}
}

class MDNodeSDNode : SDNode
{
	public readonly MDNode mMD;

	public this(MDNode node, SDVTList types) : base(ISD.MDNODE_SDNODE, .(), types)
	{
		mMD = node;
	}
}

class RegisterSDNode : SDNode
{
	public readonly Register mRegister;

	public this(Register register, SDVTList types) : base(ISD.Register, .(), types)
	{
		mRegister = register;
	}
}

class RegisterMaskSDNode : SDNode
{
	public readonly uint8* mMask;

	public this(uint8* mask, SDVTList types) : base(ISD.RegisterMask, .(), types)
	{
		mMask = mask;
	}
}

class BlockAddressSDNode : SDNode
{
	public readonly BlockAddress mAddress;
	public readonly int64 mOffset;
	public readonly uint32 mTargetFlags;

	public this(int32 opcode, SDVTList types, BlockAddress address, int64 offset, uint32 targetFlags) : base(opcode, .(), types)
	{
		mAddress = address;
		mOffset = offset;
		mTargetFlags = targetFlags;
	}
}

class LabelSDNode : SDNode
{
	public readonly MCSymbol mLabel;

	public this(int32 opcode, SDLoc loc, SDVTList types, MCSymbol label) : base(opcode, loc, types)
	{
		mLabel = label;
	}
}

class ExternalSymbolSDNode : SDNode
{
	/// Lives as long as the machine function.
	public readonly String mSymbol;
	public readonly uint32 mTargetFlags;

	public this(bool isTarget, String symbol, uint32 targetFlags, SDVTList types) : base(isTarget ? ISD.TargetExternalSymbol : ISD.ExternalSymbol, .(), types)
	{
		mSymbol = symbol;
		mTargetFlags = targetFlags;
	}
}

class MCSymbolSDNode : SDNode
{
	public readonly MCSymbol mSymbol;

	public this(MCSymbol symbol, SDVTList types) : base(ISD.MCSymbol, .(), types)
	{
		mSymbol = symbol;
	}
}

class CondCodeSDNode : SDNode
{
	public readonly CondCode mCondition;

	public this(CondCode condition, SDVTList types) : base(ISD.CONDCODE, .(), types)
	{
		mCondition = condition;
	}
}

/// A type as an operand.
class VTSDNode : SDNode
{
	public readonly EVT mVT;

	public this(EVT type, SDVTList types) : base(ISD.VALUETYPE, .(), types)
	{
		mVT = type;
	}
}

abstract class LSBaseSDNode : MemSDNode
{
	public this(int32 opcode, SDLoc loc, SDVTList types, MemIndexedMode mode, EVT memoryVT, MachineMemOperand mmo) : base(opcode, loc, types, memoryVT, mmo)
	{
		SetExtra(cAddressingModeShift, (int)mode);
	}

	public SDValue Offset => this[(mOpcode == ISD.LOAD) ? 2 : 3];
	public MemIndexedMode AddressingMode => (.)Extra(cAddressingModeShift, 3);
	public bool IsIndexed => AddressingMode != .Unindexed;
	public bool IsUnindexed => AddressingMode == .Unindexed;
}

class LoadSDNode : LSBaseSDNode
{
	public this(SDLoc loc, SDVTList types, MemIndexedMode mode, LoadExtType extType, EVT memoryVT, MachineMemOperand mmo) :
		base(ISD.LOAD, loc, types, mode, memoryVT, mmo)
	{
		SetExtra(cExtTypeShift, (int)extType);
	}

	public LoadExtType ExtensionType => (.)Extra(cExtTypeShift, 2);
}

class StoreSDNode : LSBaseSDNode
{
	public this(SDLoc loc, SDVTList types, MemIndexedMode mode, bool isTruncating, EVT memoryVT, MachineMemOperand mmo) :
		base(ISD.STORE, loc, types, mode, memoryVT, mmo)
	{
		SetBit(cTruncatingBit, isTruncating);
	}

	public bool IsTruncatingStore => HasBit(cTruncatingBit);
	/// The value that is stored.
	public SDValue Val => this[1];
}

/// VP_LOAD, VP_STORE and their strided relatives.
class VPLoadStoreSDNode : MemSDNode
{
	public this(int32 opcode, SDLoc loc, SDVTList types, MemIndexedMode mode, EVT memoryVT, MachineMemOperand mmo) : base(opcode, loc, types, memoryVT, mmo)
	{
		SetExtra(cAddressingModeShift, (int)mode);
	}

	/// For the loads.
	public this(int32 opcode, SDLoc loc, SDVTList types, MemIndexedMode mode, LoadExtType extType, bool isExpanding, EVT memoryVT, MachineMemOperand mmo) :
		this(opcode, loc, types, mode, memoryVT, mmo)
	{
		SetExtra(cExtTypeShift, (int)extType);
		SetBit(cExpandingBit, isExpanding);
	}

	/// For the stores.
	public this(int32 opcode, SDLoc loc, SDVTList types, MemIndexedMode mode, bool isTruncating, bool isCompressing, EVT memoryVT, MachineMemOperand mmo) :
		this(opcode, loc, types, mode, memoryVT, mmo)
	{
		SetBit(cTruncatingBit, isTruncating);
		SetBit(cCompressingBit, isCompressing);
	}

	public bool IsLoad => (mOpcode == ISD.VP_LOAD) || (mOpcode == ISD.EXPERIMENTAL_VP_STRIDED_LOAD);
	public bool IsStrided => (mOpcode == ISD.EXPERIMENTAL_VP_STRIDED_LOAD) || (mOpcode == ISD.EXPERIMENTAL_VP_STRIDED_STORE);
	int FirstAfterOffset => IsLoad ? 3 : 4;
	/// Of the stores.
	public SDValue Val => this[1];
	public SDValue Offset => this[FirstAfterOffset - 1];
	/// Of the strided ones.
	public SDValue Stride => this[FirstAfterOffset];
	public SDValue Mask => this[FirstAfterOffset + (IsStrided ? 1 : 0)];
	public SDValue VectorLength => this[FirstAfterOffset + (IsStrided ? 2 : 1)];
	public MemIndexedMode AddressingMode => (.)Extra(cAddressingModeShift, 3);
	public bool IsIndexed => AddressingMode != .Unindexed;
	public bool IsUnindexed => AddressingMode == .Unindexed;
	public LoadExtType ExtensionType => (.)Extra(cExtTypeShift, 2);
	public bool IsExpandingLoad => HasBit(cExpandingBit);
	public bool IsTruncatingStore => HasBit(cTruncatingBit);
	public bool IsCompressingStore => HasBit(cCompressingBit);
}

class VPLoadFFSDNode : MemSDNode
{
	public this(SDLoc loc, SDVTList types, EVT memoryVT, MachineMemOperand mmo) : base(ISD.VP_LOAD_FF, loc, types, memoryVT, mmo)
	{
	}

	public SDValue Mask => this[2];
	public SDValue VectorLength => this[3];
}

abstract class MaskedLoadStoreSDNode : MemSDNode
{
	public this(int32 opcode, SDLoc loc, SDVTList types, MemIndexedMode mode, EVT memoryVT, MachineMemOperand mmo) : base(opcode, loc, types, memoryVT, mmo)
	{
		SetExtra(cAddressingModeShift, (int)mode);
	}

	public SDValue Offset => this[(mOpcode == ISD.MLOAD) ? 2 : 3];
	public SDValue Mask => this[(mOpcode == ISD.MLOAD) ? 3 : 4];
	public MemIndexedMode AddressingMode => (.)Extra(cAddressingModeShift, 3);
	public bool IsIndexed => AddressingMode != .Unindexed;
	public bool IsUnindexed => AddressingMode == .Unindexed;
}

class MaskedLoadSDNode : MaskedLoadStoreSDNode
{
	public this(SDLoc loc, SDVTList types, MemIndexedMode mode, LoadExtType extType, bool isExpanding, EVT memoryVT, MachineMemOperand mmo) :
		base(ISD.MLOAD, loc, types, mode, memoryVT, mmo)
	{
		SetExtra(cExtTypeShift, (int)extType);
		SetBit(cExpandingBit, isExpanding);
	}

	public LoadExtType ExtensionType => (.)Extra(cExtTypeShift, 2);
	public SDValue PassThru => this[4];
	public bool IsExpandingLoad => HasBit(cExpandingBit);
}

class MaskedStoreSDNode : MaskedLoadStoreSDNode
{
	public this(SDLoc loc, SDVTList types, MemIndexedMode mode, bool isTruncating, bool isCompressing, EVT memoryVT, MachineMemOperand mmo) :
		base(ISD.MSTORE, loc, types, mode, memoryVT, mmo)
	{
		SetBit(cTruncatingBit, isTruncating);
		SetBit(cCompressingBit, isCompressing);
	}

	public bool IsTruncatingStore => HasBit(cTruncatingBit);
	/// Packs the elements that are stored.
	public bool IsCompressingStore => HasBit(cCompressingBit);
	public SDValue Val => this[1];
}

class VPGatherScatterSDNode : MemSDNode
{
	public this(int32 opcode, SDLoc loc, SDVTList types, EVT memoryVT, MachineMemOperand mmo, MemIndexType indexType) : base(opcode, loc, types, memoryVT, mmo)
	{
		SetExtra(cAddressingModeShift, (int)indexType);
	}

	int First => (mOpcode == ISD.VP_GATHER) ? 2 : 3;
	public MemIndexType IndexType => (.)Extra(cAddressingModeShift, 3);
	public bool IsIndexScaled => !((ConstantSDNode)Scale.mNode).IsOne;
	public bool IsIndexSigned => IndexType == .SignedScaled;
	public SDValue Index => this[First];
	public SDValue Scale => this[First + 1];
	public SDValue Mask => this[First + 2];
	public SDValue VectorLength => this[First + 3];
	/// Of a scatter.
	public SDValue Val => this[1];
}

class MaskedGatherScatterSDNode : MemSDNode
{
	public this(int32 opcode, SDLoc loc, SDVTList types, EVT memoryVT, MachineMemOperand mmo, MemIndexType indexType) : base(opcode, loc, types, memoryVT, mmo)
	{
		SetExtra(cAddressingModeShift, (int)indexType);
	}

	public MemIndexType IndexType => (.)Extra(cAddressingModeShift, 3);
	public bool IsIndexScaled => !((ConstantSDNode)Scale.mNode).IsOne;
	public bool IsIndexSigned => IndexType == .SignedScaled;
	public SDValue Mask => this[2];
	public SDValue Index => this[4];
	public SDValue Scale => this[5];
}

class MaskedGatherSDNode : MaskedGatherScatterSDNode
{
	public this(SDLoc loc, SDVTList types, EVT memoryVT, MachineMemOperand mmo, MemIndexType indexType, LoadExtType extType) :
		base(ISD.MGATHER, loc, types, memoryVT, mmo, indexType)
	{
		SetExtra(cExtTypeShift, (int)extType);
	}

	public SDValue PassThru => this[1];
	public LoadExtType ExtensionType => (.)Extra(cExtTypeShift, 2);
}

class MaskedScatterSDNode : MaskedGatherScatterSDNode
{
	public this(SDLoc loc, SDVTList types, EVT memoryVT, MachineMemOperand mmo, MemIndexType indexType, bool isTruncating) :
		base(ISD.MSCATTER, loc, types, memoryVT, mmo, indexType)
	{
		SetBit(cTruncatingBit, isTruncating);
	}

	public bool IsTruncatingStore => HasBit(cTruncatingBit);
	public SDValue Val => this[1];
}

class MaskedHistogramSDNode : MaskedGatherScatterSDNode
{
	public this(SDLoc loc, SDVTList types, EVT memoryVT, MachineMemOperand mmo, MemIndexType indexType) :
		base(ISD.EXPERIMENTAL_VECTOR_HISTOGRAM, loc, types, memoryVT, mmo, indexType)
	{
	}

	public SDValue Inc => this[1];
	public SDValue IntID => this[6];
}

/// GET_FPENV_MEM and SET_FPENV_MEM.
class FPStateAccessSDNode : MemSDNode
{
	public this(int32 opcode, SDLoc loc, SDVTList types, EVT memoryVT, MachineMemOperand mmo) : base(opcode, loc, types, memoryVT, mmo)
	{
	}
}

/// What selection makes: a machine instruction.
class MachineSDNode : SDNode
{
	/// The complement of the opcode of the instruction.
	public this(int32 opcode, SDLoc loc, SDVTList types) : base(opcode, loc, types)
	{
	}
}

class AssertAlignSDNode : SDNode
{
	public readonly uint64 mAlign;

	public this(SDLoc loc, SDVTList types, uint64 alignment) : base(ISD.AssertAlign, loc, types)
	{
		mAlign = alignment;
	}
}

/// Comparisons. The bits say, from the highest: the result does not matter for NaNs, true for unordered, less, greater, equal.
enum CondCode : uint8
{
	case SETFALSE, SETOEQ, SETOGT, SETOGE, SETOLT, SETOLE, SETONE, SETO, SETUO, SETUEQ, SETUGT, SETUGE, SETULT, SETULE, SETUNE, SETTRUE;
	case SETFALSE2, SETEQ, SETGT, SETGE, SETLT, SETLE, SETNE, SETTRUE2;
	case SETCC_INVALID;

	public bool IsSignedInt => (this == .SETGT) || (this == .SETGE) || (this == .SETLT) || (this == .SETLE);
	public bool IsUnsignedInt => (this == .SETUGT) || (this == .SETUGE) || (this == .SETULT) || (this == .SETULE);
	public bool IsIntEquality => (this == .SETEQ) || (this == .SETNE);
	public bool IsFPEquality => (this == .SETOEQ) || (this == .SETONE) || (this == .SETUEQ) || (this == .SETUNE);
	public bool IsTrueWhenEqual => ((int)this & 1) != 0;
	/// 0 if it is false for unordered operands, 1 if true, 2 if it does not matter.
	public int UnorderedFlavor => ((int)this >> 3) & 3;

	/// The condition for swapped operands.
	public Self Swapped
	{
		get
		{
			let bits = (int)this;
			return (.)((bits & ~6) | ((bits >> 1) & 2) | ((bits << 1) & 4));
		}
	}

	public Self GetInverse(bool isIntegerLike)
	{
		// Integer comparisons keep the bit for unordered, which tells unsigned ones from others.
		int bits = (int)this ^ (isIntegerLike ? 7 : 15);
		if (bits > (int)Self.SETTRUE2)
			bits &= ~8;
		return (.)bits;
	}

	/// The opposite condition for operands of the type.
	public Self GetInverse(EVT type) => GetInverse(type.IsInteger);

	/// 1 for signed comparisons, 2 for unsigned ones, 0 if the sign does not matter.
	int SignKind
	{
		get
		{
			Runtime.Assert(IsIntEquality || IsSignedInt || IsUnsignedInt, "not a comparison of integers");
			return IsIntEquality ? 0 : (IsSignedInt ? 1 : 2);
		}
	}

	/// A condition that holds if one of them does, or SETCC_INVALID.
	public static Self Or(Self a, Self b, EVT type)
	{
		if (type.IsInteger && ((a.SignKind | b.SignKind) == 3))
			return .SETCC_INVALID;
		int bits = (int)a | (int)b;
		// True for unordered operands, so that it matters again.
		if (bits > (int)Self.SETTRUE2)
			bits &= ~16;
		if (type.IsInteger && (bits == (int)Self.SETUNE))
			bits = (int)Self.SETNE;
		return (.)bits;
	}

	/// A condition that holds if both do, or SETCC_INVALID.
	public static Self And(Self a, Self b, EVT type)
	{
		if (type.IsInteger && ((a.SignKind | b.SignKind) == 3))
			return .SETCC_INVALID;
		let result = (Self)((int)a & (int)b);
		if (type.IsInteger)
		{
			switch (result)
			{
			case .SETUO: return .SETFALSE;
			case .SETOEQ, .SETUEQ: return .SETEQ;
			case .SETOLT: return .SETULT;
			case .SETOGT: return .SETUGT;
			default:
			}
		}
		return result;
	}
}
