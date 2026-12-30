// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/Analysis/MemorySSA.h and llvm/lib/Analysis/MemorySSA.cpp
using System;
using System.Collections;
using System.Diagnostics;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Support;

namespace BeefLLVM.Analysis;

/// A state of the whole memory, or a use of one. Accesses form an SSA graph of their own: every write defines a new
/// state based on the previous one, and phi nodes merge states where control flow meets.
abstract class MemoryAccess : User
{
	protected const int cNoID = -1;

	public BasicBlock mBlock;
	/// Numbers the states in the order of their creation. 0 is the state at function entry, uses have none.
	public int mID = cNoID;
	/// All accesses of the block, in order.
	public MemoryAccess mPrev, mNext;
	/// Definitions and phi nodes of the block, in order.
	public MemoryAccess mPrevDef, mNextDef;
	/// Position in the block. Only valid as long as BlockAccesses.mIsNumbered says so.
	public int mNumber;
	/// Removed accesses stay allocated, so that code that keeps lists of them can tell.
	public bool mIsRemoved;
	/// What the users of a removed access refer to now.
	public MemoryAccess mReplacement;

	public this(Context context, BasicBlock block) : base(context.VoidType)
	{
		mBlock = block;
	}

	/// This access or, if it was removed, what took its place.
	public MemoryAccess Current
	{
		get
		{
			var access = this;
			while (access.mIsRemoved && (access.mReplacement != null))
				access = access.mReplacement;
			return access;
		}
	}

	public void ReplaceWith(MemoryAccess access)
	{
		mReplacement = access;
		ReplaceAllUsesWith(access);
	}

	protected static void AppendID(MemoryAccess access, String text)
	{
		if ((access == null) || (access.mID == 0))
			text.Append("liveOnEntry");
		else
			access.mID.ToString(text);
	}
}

/// The access of an instruction.
abstract class MemoryUseOrDef : MemoryAccess
{
	public readonly Instruction mInst;
	/// The ID of the optimized access when it was set, to notice later changes of it.
	protected int mOptimizedID = cNoID;

	public this(Context context, Instruction inst, BasicBlock block) : base(context, block)
	{
		mInst = inst;
		AddOperand(null);
	}

	/// The state of the memory in front of the instruction.
	public MemoryAccess Defining { get => (MemoryAccess)GetOperand(0); set => SetOperand(0, value); }
	/// The nearest dominating access that may really write to the memory of the instruction.
	public abstract MemoryAccess Optimized { get; }
	public bool IsOptimized => (Optimized != null) && (mOptimizedID == Optimized.mID);
	public abstract void SetOptimized(MemoryAccess access);
	public abstract void ResetOptimized();
}

/// An instruction that only reads. Its defining access moves up to the optimized one.
class MemoryUse : MemoryUseOrDef
{
	public this(Context context, Instruction inst, BasicBlock block) : base(context, inst, block)
	{
	}

	public override MemoryAccess Optimized => Defining;

	public override void SetOptimized(MemoryAccess access)
	{
		mOptimizedID = access.mID;
		Defining = access;
	}

	public override void ResetOptimized()
	{
		mOptimizedID = cNoID;
	}

	public override void ToString(String text)
	{
		text.Append("MemoryUse(");
		AppendID(Defining, text);
		text.Append(')');
	}
}

/// An instruction that may write, or that orders other accesses.
class MemoryDef : MemoryUseOrDef
{
	public this(Context context, Instruction inst, BasicBlock block, int id) : base(context, inst, block)
	{
		mID = id;
		AddOperand(null);
	}

	public override MemoryAccess Optimized => (MemoryAccess)GetOperand(1);

	public override void SetOptimized(MemoryAccess access)
	{
		SetOperand(1, access);
		mOptimizedID = access.mID;
	}

	public override void ResetOptimized()
	{
		mOptimizedID = cNoID;
		SetOperand(1, null);
	}

	public override void ToString(String text)
	{
		text.AppendF("{} = MemoryDef(", mID);
		AppendID(Defining, text);
		text.Append(')');
		if (IsOptimized)
		{
			text.Append("->");
			AppendID(Optimized, text);
		}
	}
}

class MemoryPhi : MemoryAccess
{
	/// The predecessors, in the order of the operands.
	public List<BasicBlock> mBlocks = new .() ~ delete _;

	public this(Context context, BasicBlock block, int id) : base(context, block)
	{
		mID = id;
	}

	public int NumIncoming => mBlocks.Count;
	public MemoryAccess GetIncomingValue(int index) => (MemoryAccess)GetOperand(index);
	public void SetIncomingValue(int index, MemoryAccess value) => SetOperand(index, value);
	public MemoryAccess GetValueFor(BasicBlock pred) => GetIncomingValue(mBlocks.IndexOf(pred));

	public void AddIncoming(MemoryAccess value, BasicBlock pred)
	{
		AddOperand(value);
		mBlocks.Add(pred);
	}

	/// Moves the last entry into the place of the removed one.
	public void RemoveIncoming(int index)
	{
		let last = NumIncoming - 1;
		SetIncomingValue(index, GetIncomingValue(last));
		RemoveOperand(last);
		mBlocks[index] = mBlocks[last];
		mBlocks.PopBack();
	}

	public void RemoveIncomingIf(delegate bool(MemoryAccess value, BasicBlock pred) predicate)
	{
		int index = 0;
		while (index < NumIncoming)
		{
			if (predicate(GetIncomingValue(index), mBlocks[index]))
				RemoveIncoming(index);
			else
				index++;
		}
	}

	public void RemoveIncomingBlock(BasicBlock pred) => RemoveIncomingIf(scope (value, block) => block == pred);

	/// The value that all entries have, or null.
	public MemoryAccess SingleValue
	{
		get
		{
			for (int i = 1; i < NumIncoming; i++)
			{
				if (GetIncomingValue(i) != GetIncomingValue(0))
					return null;
			}
			return (NumIncoming == 0) ? null : GetIncomingValue(0);
		}
	}

	public override void ToString(String text)
	{
		text.AppendF("{} = MemoryPhi(", mID);
		for (int i < NumIncoming)
		{
			if (i > 0)
				text.Append(',');
			text.Append('{');
			if (mBlocks[i].HasName)
				text.Append(mBlocks[i].Name);
			else
				AsmWriter.PrintOperand(mBlocks[i], text, false);
			text.Append(',');
			AppendID(GetIncomingValue(i), text);
			text.Append('}');
		}
		text.Append(')');
	}
}

/// The accesses of one block. There is always at least one.
class BlockAccesses
{
	public MemoryAccess mFirst, mLast;
	public MemoryAccess mFirstDef, mLastDef;
	public bool mIsNumbered;

	public MemoryPhi Phi => mFirst as MemoryPhi;

	/// Null for next means the end.
	public void Insert(MemoryAccess access, MemoryAccess next)
	{
		mIsNumbered = false;
		access.mNext = next;
		access.mPrev = (next != null) ? next.mPrev : mLast;
		if (access.mPrev != null)
			access.mPrev.mNext = access;
		else
			mFirst = access;
		if (next != null)
			next.mPrev = access;
		else
			mLast = access;
		if (access is MemoryUse)
			return;

		var nextDef = next;
		while (nextDef is MemoryUse)
			nextDef = nextDef.mNext;
		access.mNextDef = nextDef;
		access.mPrevDef = (nextDef != null) ? nextDef.mPrevDef : mLastDef;
		if (access.mPrevDef != null)
			access.mPrevDef.mNextDef = access;
		else
			mFirstDef = access;
		if (nextDef != null)
			nextDef.mPrevDef = access;
		else
			mLastDef = access;
	}

	public void Remove(MemoryAccess access)
	{
		if (access.mPrev != null)
			access.mPrev.mNext = access.mNext;
		else
			mFirst = access.mNext;
		if (access.mNext != null)
			access.mNext.mPrev = access.mPrev;
		else
			mLast = access.mPrev;
		access.mPrev = access.mNext = null;
		if (access is MemoryUse)
			return;
		if (access.mPrevDef != null)
			access.mPrevDef.mNextDef = access.mNextDef;
		else
			mFirstDef = access.mNextDef;
		if (access.mNextDef != null)
			access.mNextDef.mPrevDef = access.mPrevDef;
		else
			mLastDef = access.mPrevDef;
		access.mPrevDef = access.mNextDef = null;
	}
}

/// Describes what an instruction reads: a memory location, or what a call accesses. Equal calls access the same.
struct MemoryLocOrCall : IHashable
{
	public CallBase mCall;
	public MemoryLocation mLocation;

	public this(Instruction inst)
	{
		mCall = inst as CallBase;
		mLocation = ((mCall == null) && (inst.mOpcode != .Fence)) ? MemoryLocation.Get(inst) : MemoryLocation.Unknown;
	}

	public static bool operator==(Self a, Self b)
	{
		if ((a.mCall == null) || (b.mCall == null))
			return (a.mCall == b.mCall) && (a.mLocation == b.mLocation);
		if ((a.mCall.Callee != b.mCall.Callee) || (a.mCall.mNumArgs != b.mCall.mNumArgs))
			return false;
		for (int i < a.mCall.mNumArgs)
		{
			if (a.mCall.GetOperand(i) != b.mCall.GetOperand(i))
				return false;
		}
		return true;
	}

	public int GetHashCode()
	{
		if (mCall == null)
			return mLocation.GetHashCode();
		int hash = (int)Internal.UnsafeCastToPtr(mCall.Callee) / 16;
		for (int i < mCall.mNumArgs)
			hash = hash &* 31 &+ (int)Internal.UnsafeCastToPtr(mCall.GetOperand(i)) / 16;
		return hash;
	}
}

/// The states of memory in a function and which instructions make and use them.
class MemorySSA : IAnalysis<MemorySSA>
{
	public enum Place
	{
		case Beginning, End, BeforeTerminator;
	}

	public readonly IRFunction mFunc;
	public readonly AAResults mAA;
	public readonly DominatorTree mTree;
	/// How many definitions a walk may look at.
	public readonly int mCheckLimit;
	public MemoryDef mLiveOnEntry;
	Dictionary<BasicBlock, BlockAccesses> mBlocks = new .() ~ DeleteDictionaryAndValues!(_);
	/// By instruction, or by block for phi nodes.
	Dictionary<Value, MemoryAccess> mAccesses = new .() ~ delete _;
	/// Owns all accesses, including removed ones.
	List<MemoryAccess> mAll = new .() ~ DeleteContainerAndItems!(_);
	int mNextID;
	bool mAreUsesOptimized;
	MemorySSAWalker mWalker ~ delete _;

	public static MemorySSA Run(IRFunction func, AnalysisManager analyses) =>
		new .(func, analyses.Get<AAResults>(func), analyses.Get<DominatorTree>(func), analyses.GetOption("memssa-check-limit", 100));
	public static bool DependsOnlyOnCFG => false;
	public static bool IsStateless => false;

	public this(IRFunction func, AAResults aa, DominatorTree tree, int checkLimit = 100)
	{
		mFunc = func;
		mAA = aa;
		mTree = tree;
		mCheckLimit = checkLimit;
		mWalker = new .(this);
		Build();
	}

	/// Finds the accesses that may really write to what an instruction reads.
	public MemorySSAWalker Walker => mWalker;

	public MemoryUseOrDef GetAccess(Instruction inst)
	{
		mAccesses.TryGetValue(inst, let access);
		return (MemoryUseOrDef)access;
	}

	public MemoryPhi GetPhi(BasicBlock block)
	{
		mAccesses.TryGetValue(block, let access);
		return (MemoryPhi)access;
	}

	/// Null if the block has no accesses.
	public BlockAccesses GetBlock(BasicBlock block)
	{
		mBlocks.TryGetValue(block, let accesses);
		return accesses;
	}

	public MemoryAccess GetFirstDef(BasicBlock block) => GetBlock(block)?.mFirstDef;
	public MemoryAccess GetLastDef(BasicBlock block) => GetBlock(block)?.mLastDef;

	BlockAccesses GetOrCreateBlock(BasicBlock block)
	{
		if (mBlocks.TryAdd(block, ?, let value))
			*value = new .();
		return *value;
	}

	// Construction

	void Build()
	{
		let query = scope AAQuery(mAA);
		let context = mFunc.Context;
		mLiveOnEntry = new .(context, null, mFunc.mFirst, mNextID++);
		mAll.Add(mLiveOnEntry);
		let defBlocks = scope HashSet<BasicBlock>();
		for (let block in mFunc.Blocks)
		{
			for (let inst in block.Instructions)
			{
				let access = CreateAccess(inst, query, null);
				if (access == null)
					continue;
				GetOrCreateBlock(block).Insert(access, null);
				if (access is MemoryDef)
					defBlocks.Add(block);
			}
		}

		let phiBlocks = scope List<BasicBlock>();
		IteratedDominanceFrontier.Calculate<BasicBlock>(mTree, defBlocks, null, phiBlocks);
		for (let block in phiBlocks)
			CreatePhi(block);

		// Defining accesses are found on the way down the dominator tree.
		let visited = scope HashSet<BasicBlock>();
		Rename(mTree.mRootNode, mLiveOnEntry, visited, false, false);
		for (let block in mFunc.Blocks)
		{
			if (!visited.Contains(block))
				MarkUnreachable(block);
		}
	}

	static bool IsOrdered(Instruction inst)
	{
		if ((inst.mOpcode != .Load) && (inst.mOpcode != .Store))
			return false;
		return !IsUnordered((MemoryInst)inst);
	}

	/// Neither volatile nor stronger than unordered atomic.
	static bool IsUnordered(MemoryInst inst) => (inst.mOrdering <= .Unordered) && !inst.IsVolatile;

	/// Assumptions and other markers are said to write memory only to keep them in place.
	static bool IsMarker(CallBase call)
	{
		switch (call.IntrinsicBase)
		{
		case "llvm.allow.runtime.check", "llvm.allow.ubsan.check", "llvm.assume", "llvm.experimental.noalias.scope.decl", "llvm.pseudoprobe": return true;
		default: return false;
		}
	}

	/// Null for instructions that do not touch memory. With a template, the access is of the same kind.
	MemoryUseOrDef CreateAccess(Instruction inst, AAQuery query, MemoryUseOrDef template)
	{
		let call = inst as CallBase;
		if ((call != null) && IsMarker(call))
			return null;
		if (!inst.MayReadOrWriteMemory)
			return null;
		bool isDef, isUse;
		if (template != null)
		{
			isDef = template is MemoryDef;
			isUse = !isDef;
		}
		else
		{
			let info = query.GetModRefInfo(inst, (MemoryLocation?)null);
			isDef = info.IsMod || IsOrdered(inst);
			isUse = info.IsRef;
		}
		MemoryUseOrDef access;
		if (isDef)
			access = new MemoryDef(inst.Context, inst, inst.mParent, mNextID++);
		else if (isUse)
		{
			access = new MemoryUse(inst.Context, inst, inst.mParent);
			if (IsTriviallyLiveOnEntry(inst, query))
				access.SetOptimized(mLiveOnEntry);
		}
		else
			return null;
		mAll.Add(access);
		mAccesses[inst] = access;
		return access;
	}

	/// Loads from memory that never changes.
	public static bool IsTriviallyLiveOnEntry(Instruction inst, AAQuery query) => (inst.mOpcode == .Load)
		&& ((inst.GetMetadata((.)MDKind.InvariantLoad) != null) || !query.GetModRefInfoMask(MemoryLocation.Get(inst)).IsMod);

	/// Sets the definitions of uses, definitions and phi entries in the subtree of a node. With renameAll also those that
	/// have one already.
	void Rename(DomTreeNode<BasicBlock> root, MemoryAccess incoming, HashSet<BasicBlock> visited, bool skipVisited, bool renameAll)
	{
		if (!visited.Add(root.mBlock) && skipVisited)
			return;
		let stack = scope List<(DomTreeNode<BasicBlock> node, int child, MemoryAccess incoming)>();
		let start = RenameBlock(root.mBlock, incoming, renameAll);
		RenameSuccessorPhis(root.mBlock, start, renameAll);
		stack.Add((root, 0, start));
		while (!stack.IsEmpty)
		{
			let top = &stack.Back;
			if (top.child == top.node.mChildren.Count)
			{
				stack.PopBack();
				continue;
			}
			let child = top.node.mChildren[top.child++];
			var value = top.incoming;
			if (!visited.Add(child.mBlock) && skipVisited)
				value = GetLastDef(child.mBlock) ?? value;
			else
				value = RenameBlock(child.mBlock, value, renameAll);
			RenameSuccessorPhis(child.mBlock, value, renameAll);
			stack.Add((child, 0, value));
		}
	}

	/// Renames everything below a block whose accesses changed. Null for incoming if the block starts with a phi node.
	public void RenameFrom(BasicBlock block, MemoryAccess incoming, HashSet<BasicBlock> visited) =>
		Rename(mTree.GetNode(block), incoming, visited, true, true);

	/// Returns the state at the end of the block.
	MemoryAccess RenameBlock(BasicBlock block, MemoryAccess incoming, bool renameAll)
	{
		var value = incoming;
		for (var access = GetBlock(block)?.mFirst; access != null; access = access.mNext)
		{
			if (let useOrDef = access as MemoryUseOrDef)
			{
				if ((useOrDef.Defining == null) || renameAll)
					useOrDef.Defining = value;
			}
			if (!(access is MemoryUse))
				value = access;
		}
		return value;
	}

	void RenameSuccessorPhis(BasicBlock block, MemoryAccess incoming, bool renameAll)
	{
		let term = block.Terminator;
		for (int i < term.NumSuccessors)
		{
			let phi = GetPhi(term.GetSuccessor(i));
			if (phi == null)
				continue;
			if (!renameAll)
			{
				phi.AddIncoming(incoming, block);
				continue;
			}
			for (int j < phi.NumIncoming)
			{
				if (phi.mBlocks[j] == block)
					phi.SetIncomingValue(j, incoming);
			}
		}
	}

	void MarkUnreachable(BasicBlock block)
	{
		let term = block.Terminator;
		for (int i < term.NumSuccessors)
		{
			let successor = term.GetSuccessor(i);
			if (mTree.IsReachable(successor))
				GetPhi(successor)?.AddIncoming(mLiveOnEntry, block);
		}
		var next = GetBlock(block)?.mFirst;
		while (next != null)
		{
			let access = next;
			next = access.mNext;
			if (let useOrDef = access as MemoryUseOrDef)
				useOrDef.Defining = mLiveOnEntry;
			else
				Unlink(access);
		}
	}

	// Changes, for the updater

	public MemoryPhi CreatePhi(BasicBlock block)
	{
		let phi = new MemoryPhi(mFunc.Context, block, mNextID++);
		mAll.Add(phi);
		mAccesses[block] = phi;
		Insert(phi, block, .Beginning);
		return phi;
	}

	/// Null if the instruction does not touch memory.
	public MemoryUseOrDef CreateDefinedAccess(Instruction inst, MemoryAccess defining, MemoryUseOrDef template = null)
	{
		let access = CreateAccess(inst, scope .(mAA), template);
		if (access != null)
			access.Defining = defining;
		return access;
	}

	public void Insert(MemoryAccess access, BasicBlock block, Place place)
	{
		let accesses = GetOrCreateBlock(block);
		var next = (place == .Beginning) ? accesses.mFirst : null;
		if ((next is MemoryPhi) && !(access is MemoryPhi))
			next = next.mNext;
		accesses.Insert(access, next);
	}

	/// In front of next, or at the end if it is null.
	public void InsertBefore(MemoryAccess access, BasicBlock block, MemoryAccess next) => GetOrCreateBlock(block).Insert(access, next);

	void Unlink(MemoryAccess access)
	{
		let accesses = GetBlock(access.mBlock);
		accesses.Remove(access);
		if (accesses.mFirst == null)
		{
			mBlocks.Remove(access.mBlock);
			delete accesses;
		}
	}

	void PrepareMove(MemoryAccess access, BasicBlock block)
	{
		Unlink(access);
		if (let def = access as MemoryDef)
			def.ResetOptimized();
		access.mBlock = block;
	}

	public void Move(MemoryUseOrDef access, BasicBlock block, MemoryAccess next)
	{
		PrepareMove(access, block);
		InsertBefore(access, block, next);
	}

	public void Move(MemoryAccess access, BasicBlock block, Place place)
	{
		if (access is MemoryPhi)
		{
			mAccesses.Remove(access.mBlock);
			mAccesses[block] = access;
		}
		PrepareMove(access, block);
		Insert(access, block, place);
	}

	/// The access must not have uses anymore.
	public void Remove(MemoryAccess access)
	{
		Debug.Assert(!access.HasUses);
		let useOrDef = access as MemoryUseOrDef;
		Value key = access.mBlock;
		if (useOrDef != null)
		{
			key = useOrDef.mInst;
			useOrDef.ResetOptimized();
		}
		if (mAccesses.TryGetValue(key, let found) && (found == access))
			mAccesses.Remove(key);
		Unlink(access);
		access.DropAllReferences();
		access.mIsRemoved = true;
	}

	// Dominance

	public bool LocallyDominates(MemoryAccess a, MemoryAccess b)
	{
		if (a == b)
			return true;
		if (b == mLiveOnEntry)
			return false;
		if (a == mLiveOnEntry)
			return true;
		let accesses = GetBlock(a.mBlock);
		if (!accesses.mIsNumbered)
		{
			int number = 0;
			for (var access = accesses.mFirst; access != null; access = access.mNext)
				access.mNumber = ++number;
			accesses.mIsNumbered = true;
		}
		return a.mNumber < b.mNumber;
	}

	public bool Dominates(MemoryAccess a, MemoryAccess b)
	{
		if (a == b)
			return true;
		if (b == mLiveOnEntry)
			return false;
		return (a.mBlock != b.mBlock) ? mTree.Dominates(a.mBlock, b.mBlock) : LocallyDominates(a, b);
	}

	public bool Dominates(MemoryAccess access, Use* use)
	{
		let phi = use.mUser as MemoryPhi;
		if (phi == null)
			return Dominates(access, (MemoryAccess)use.mUser);
		let pred = phi.mBlocks[use.OperandIndex];
		return (pred != access.mBlock) ? mTree.Dominates(access.mBlock, pred) : LocallyDominates(access, (MemoryAccess)use.mValue);
	}

	// Clobbers

	/// The use may be moved in front of the other load.
	static bool AreReorderable(MemoryInst use, MemoryInst load)
	{
		if (use.IsVolatile && load.IsVolatile)
			return false;
		return (use.mOrdering != .SequentiallyConsistent) && (load.mOrdering < .Acquire);
	}

	/// The definition may change the location or, for calls, what the instruction accesses. The instruction may be null.
	public static bool Clobbers(MemoryDef def, MemoryLocation location, Instruction use, AAQuery query)
	{
		if (let call = def.mInst as CallBase)
		{
			if (IsMarker(call) || (call.IntrinsicBase == "llvm.invariant.start") || (call.IntrinsicBase == "llvm.invariant.end"))
				return false;
		}
		if (let call = use as CallBase)
			return !query.GetModRefInfo(def.mInst, call).IsNone;
		if ((def.mInst.mOpcode == .Load) && (use != null) && (use.mOpcode == .Load))
			return !AreReorderable((MemoryInst)use, (MemoryInst)def.mInst);
		return query.GetModRefInfo(def.mInst, location).IsMod;
	}

	public static bool Clobbers(MemoryDef def, MemoryUseOrDef use, MemoryLocOrCall what, AAQuery query) =>
		Clobbers(def, what.mLocation, use.mInst, query);

	/// Moves the defining accesses of all uses up to what may really write to their memory.
	public void EnsureOptimizedUses()
	{
		if (mAreUsesOptimized)
			return;
		scope UseOptimizer(this).Run();
		mAreUsesOptimized = true;
	}

	// Printing and checking

	class Notes : IAsmNotes
	{
		public MemorySSA mMemory;
		/// Set to also print the result of the walker.
		public AAQuery mQuery;

		public void OnBlock(BasicBlock block, String text)
		{
			if (let phi = mMemory.GetPhi(block))
				text.AppendF("; {}\n", phi);
		}

		public void OnInstruction(Instruction inst, String text)
		{
			let access = mMemory.GetAccess(inst);
			if (access == null)
				return;
			let clobber = (mQuery != null) ? mMemory.Walker.GetClobber(access, mQuery) : null;
			text.AppendF("; {}", access);
			if (clobber != null)
			{
				text.Append(" - clobbered by ");
				if (clobber == mMemory.mLiveOnEntry)
					text.Append("liveOnEntry");
				else
					clobber.ToString(text);
			}
			text.Append('\n');
		}
	}

	public void Print(String text, bool walk = false)
	{
		let notes = scope Notes() { mMemory = this };
		if (walk)
			notes.mQuery = scope:: AAQuery(mAA);
		AsmWriter.PrintFunction(mFunc, text, notes);
	}

	/// Stops the program if the graph does not fit the function.
	public void Verify()
	{
		void Check(bool condition, StringView message)
		{
			if (!condition)
				Runtime.FatalError(scope $"MemorySSA of {mFunc.Name} is broken: {message}");
		}

		void CheckUses(MemoryAccess access)
		{
			for (let use in access.Uses)
				Check(!((MemoryAccess)use.mUser).mIsRemoved && Dominates(access, use), "definition does not dominate use");
		}

		int numAccesses = 0;
		let preds = scope List<BasicBlock>();
		for (let block in mFunc.Blocks)
		{
			let accesses = GetBlock(block);
			var expected = accesses?.mFirst;
			var expectedDef = accesses?.mFirstDef;
			int number = 0;

			void CheckAccess(MemoryAccess access)
			{
				numAccesses++;
				Check(access == expected, "access list has another order than the instructions");
				Check(access.mBlock == block, "access has the wrong block");
				expected = expected.mNext;
				if (accesses.mIsNumbered)
					Check(access.mNumber > number, "numbers do not increase");
				// The checks below may number the block, which makes earlier numbers meaningless.
				number = accesses.mIsNumbered ? access.mNumber : 0;
				if (access is MemoryUse)
					return;
				Check(access == expectedDef, "definition list has another order than the instructions");
				expectedDef = expectedDef.mNextDef;
				CheckUses(access);
			}

			if (let phi = GetPhi(block))
			{
				CheckAccess(phi);
				preds.Clear();
				block.GetPredecessors(preds);
				Check(preds.Count == phi.NumIncoming, "phi has the wrong number of entries");
				for (int i < phi.NumIncoming)
				{
					Check(preds.Contains(phi.mBlocks[i]), "phi entry for a block that is no predecessor");
					for (var node = mTree.GetNode(phi.mBlocks[i]); node != null; node = node.mIDom)
					{
						if (let last = GetLastDef(node.mBlock))
						{
							Check(last == phi.GetIncomingValue(i), "phi has an incorrect incoming value");
							break;
						}
					}
				}
			}
			for (let inst in block.Instructions)
			{
				let access = GetAccess(inst);
				if (access == null)
					continue;
				CheckAccess(access);
				Check(access.Defining != null, "access without defining access");
			}
			Check((expected == null) && (expectedDef == null), "access list has too many entries");
		}
		Check(numAccesses == mAccesses.Count, "accesses of blocks or instructions that do not exist");
	}
}

/// Finds the nearest dominating access that may write to a location, looking through phi nodes.
class MemorySSAWalker
{
	struct DefPath
	{
		public MemoryLocation mLocation;
		/// Where the walk is.
		public MemoryAccess mLast;
	}

	struct AccessLocation : IHashable
	{
		public MemoryAccess mAccess;
		public MemoryLocation mLocation;

		public this(MemoryAccess access, MemoryLocation location)
		{
			mAccess = access;
			mLocation = location;
		}

		public static bool operator==(Self a, Self b) => (a.mAccess == b.mAccess) && (a.mLocation == b.mLocation);
		public int GetHashCode() => (int)Internal.UnsafeCastToPtr(mAccess) / 16 * 31 + mLocation.GetHashCode();
	}

	struct TerminatedPath
	{
		public MemoryAccess mClobber;
		public int mPath;
	}

	readonly MemorySSA mMemory;
	// The current query
	AAQuery mQuery;
	Instruction mInst;
	MemoryLocation mStartLocation;
	/// Not to be found itself when it is reached around a loop.
	MemoryAccess mSkip;
	/// How many more definitions may be looked at.
	int mLimit;
	// The state of one search through phi nodes
	List<DefPath> mPaths = new .() ~ delete _;
	HashSet<AccessLocation> mVisitedPhis = new .() ~ delete _;

	public this(MemorySSA memory)
	{
		mMemory = memory;
	}

	public MemoryAccess GetClobber(Instruction inst, AAQuery query) => GetClobber(mMemory.GetAccess(inst), query);
	public MemoryAccess GetClobber(MemoryAccess access) => GetClobber(access, scope AAQuery(mMemory.mAA));
	public MemoryAccess GetClobber(MemoryAccess access, MemoryLocation location) => GetClobber(access, location, scope AAQuery(mMemory.mAA));

	/// The nearest clobber of the location at the access or above it. Nothing is cached.
	public MemoryAccess GetClobber(MemoryAccess access, MemoryLocation location, AAQuery query)
	{
		if (location.mPtr == null)
			return access;
		if (let useOrDef = access as MemoryUseOrDef)
		{
			if ((useOrDef == mMemory.mLiveOnEntry) || IsFence(useOrDef.mInst))
				return useOrDef;
		}
		mLimit = mMemory.mCheckLimit;
		mQuery = query;
		mInst = null;
		mStartLocation = location;
		mSkip = null;
		return FindClobber(access);
	}

	static bool IsFence(Instruction inst) => (inst.mOpcode == .Fence) || (inst.mOpcode == .CatchPad) || (inst.mOpcode == .CatchRet);

	/// The nearest access above that may write to what the instruction accesses. With skipSelf, a definition that
	/// reaches itself around a loop does not count. Results are kept as the optimized access.
	public MemoryAccess GetClobber(MemoryAccess access, AAQuery query, bool skipSelf = false, bool useInvariantGroup = true)
	{
		let start = access as MemoryUseOrDef;
		if (start == null)
			return access;
		let inst = start.mInst;
		if (useInvariantGroup && (inst != null))
		{
			if (let same = GetInvariantGroupClobber(inst))
			{
				let found = mMemory.GetAccess(same);
				return (found is MemoryUse) ? found.Defining : found;
			}
		}
		let isOptimized = start.IsOptimized;
		if (isOptimized && (!skipSelf || !(start is MemoryDef)))
			return start.Optimized;
		if ((inst == null) || IsFence(inst))
			return start;
		if (MemorySSA.IsTriviallyLiveOnEntry(inst, query))
		{
			start.SetOptimized(mMemory.mLiveOnEntry);
			return mMemory.mLiveOnEntry;
		}
		mLimit = mMemory.mCheckLimit;
		mQuery = query;
		mInst = inst;
		mStartLocation = MemoryLocOrCall(inst).mLocation;
		mSkip = null;
		MemoryAccess optimized;
		if (isOptimized)
			optimized = start.Optimized;
		else
		{
			let defining = start.Defining;
			if (defining == mMemory.mLiveOnEntry)
			{
				start.SetOptimized(defining);
				return defining;
			}
			optimized = FindClobber(defining);
			start.SetOptimized(optimized);
		}
		if (!skipSelf || !(optimized is MemoryPhi) || !(start is MemoryDef) || (mLimit == 0))
			return optimized;
		mSkip = start;
		return FindClobber(optimized);
	}

	/// The most dominating load or store of the same pointer that also has invariant.group metadata.
	Instruction GetInvariantGroupClobber(Instruction inst)
	{
		if ((inst.GetMetadata((.)MDKind.InvariantGroup) == null) || inst.IsVolatile)
			return null;
		let pointer = ((MemoryInst)inst).Pointer.StripPointerCasts();
		if (pointer is Constant)
			return null;
		var best = inst;
		for (let use in pointer.Uses)
		{
			let user = use.mUser as MemoryInst;
			if ((user == null) || (user == inst) || ((user.mOpcode != .Load) && (user.mOpcode != .Store)) || !mMemory.mTree.Dominates(user, best))
				continue;
			if ((user.GetMetadata((.)MDKind.InvariantGroup) != null) && (user.Pointer == pointer) && !user.IsVolatile)
				best = user;
		}
		return (best == inst) ? null : best;
	}

	/// The last definition in front of the block of a phi node.
	MemoryAccess GetWalkTarget(MemoryPhi phi)
	{
		for (var node = mMemory.mTree.GetNode(phi.mBlock).mIDom; node != null; node = node.mIDom)
		{
			if (let last = mMemory.GetLastDef(node.mBlock))
				return last;
		}
		return mMemory.mLiveOnEntry;
	}

	/// Goes up to a clobber, a phi node or one of the given accesses. Returns whether it is a clobber.
	bool Walk(ref DefPath path, MemoryAccess stopAt = null, MemoryAccess skipStopAt = null)
	{
		let wasLimitReached = mLimit == 0;
		if (wasLimitReached)
			mLimit = 1;
		while (true)
		{
			let current = path.mLast;
			if ((current == stopAt) || (current == skipStopAt))
				return false;
			let def = current as MemoryDef;
			if (def == null)
				break;
			if (def == mMemory.mLiveOnEntry)
				return true;
			if (--mLimit == 0)
				return true;
			if (MemorySSA.Clobbers(def, path.mLocation, mInst, mQuery))
				return true;
			path.mLast = def.Defining;
		}
		if (wasLimitReached)
			mLimit = 0;
		return false;
	}

	/// The pointer is the same in every iteration of any loop.
	static bool IsLoopInvariant(Value pointer)
	{
		static bool IsInvariantBase(Value value)
		{
			let base_ = value.StripPointerCasts();
			return !(base_ is Instruction) || (base_ is AllocaInst);
		}
		let stripped = pointer.StripPointerCasts();
		if (let inst = stripped as Instruction)
		{
			if (inst.mParent.IsEntry)
				return true;
		}
		if (GEPOperator.Match(stripped, let gep))
			return IsInvariantBase(gep.Pointer) && gep.HasAllConstantIndices;
		return IsInvariantBase(stripped);
	}

	/// Continues above a phi node, once for each predecessor.
	void AddSearches(MemoryPhi phi, List<int> searches, int from)
	{
		let location = mPaths[from].mLocation;
		for (int i < phi.NumIncoming)
		{
			var translated = location;
			if (location.mPtr != null)
			{
				let address = scope PHITransAddr(location.mPtr, mMemory.mFunc.mModule.mDataLayout, null);
				if (let pointer = address.Translate(phi.mBlock, phi.mBlocks[i], mMemory.mTree, true))
					translated.mPtr = pointer;
				// A location in another iteration may have any offset from this one.
				if (!IsLoopInvariant(translated.mPtr))
					translated.mSize = .BeforeOrAfterPointer;
			}
			searches.Add(mPaths.Count);
			mPaths.Add(.() { mLocation = translated, mLast = phi.GetIncomingValue(i) });
		}
	}

	/// Follows the searches up to stopAt. Returns true if one ends at a clobber that does not dominate stopAt, so that
	/// nothing above the phi node can be the answer.
	bool IsBlocked(MemoryAccess stopAt, List<int> searches, List<int> paused, List<TerminatedPath> terminated)
	{
		while (!searches.IsEmpty)
		{
			let index = searches.PopBack();
			var path = mPaths[index];
			if (!mVisitedPhis.Add(.(path.mLast, path.mLocation)))
				continue;
			let skipStopAt = ((mSkip != null) && (path.mLocation == mStartLocation)) ? mSkip : null;
			let isClobber = Walk(ref path, stopAt, skipStopAt);
			mPaths[index] = path;
			let result = path.mLast;
			if (isClobber)
			{
				if (!mMemory.Dominates(result, stopAt))
					return true;
				terminated.Add(.() { mClobber = result, mPath = index });
			}
			else if (result == skipStopAt)
				continue;
			else if (result == stopAt)
				paused.Add(index);
			else
				AddSearches((MemoryPhi)result, searches, index);
		}
		return false;
	}

	/// The clobber that is dominated by all others.
	MemoryAccess GetLowest(List<TerminatedPath> paths)
	{
		var lowest = paths[0].mClobber;
		for (int i = 1; i < paths.Count; i++)
		{
			if (!mMemory.Dominates(paths[i].mClobber, lowest))
				lowest = paths[i].mClobber;
		}
		return lowest;
	}

	/// Looks for a clobber above a phi node that is the same for all ways into it. Returns the phi node if there is none.
	MemoryAccess OptimizePhi(MemoryPhi phi, MemoryLocation location)
	{
		mPaths.Clear();
		mVisitedPhis.Clear();
		mPaths.Add(.() { mLocation = location, mLast = phi });
		let searches = scope List<int>(), paused = scope List<int>();
		let terminated = scope List<TerminatedPath>(), clobbers = scope List<TerminatedPath>();
		AddSearches(phi, searches, 0);
		var current = phi;
		while (true)
		{
			// First up to the last definition that dominates the phi node.
			let target = GetWalkTarget(current);
			if (IsBlocked(target, searches, paused, terminated))
				return current;
			if (paused.IsEmpty)
				return GetLowest(terminated);

			// All remaining paths meet there and go on to the same clobber or phi node, unless their locations differ.
			MemoryAccess chainEnd = null;
			clobbers.Clear();
			for (let index in paused)
			{
				var path = mPaths[index];
				let isClobber = Walk(ref path);
				mPaths[index] = path;
				if (isClobber)
					clobbers.Add(.() { mClobber = path.mLast, mPath = index });
				else
					chainEnd = path.mLast;
			}
			if (!terminated.IsEmpty)
			{
				if (chainEnd == null)
				{
					chainEnd = target;
					while ((chainEnd is MemoryDef) && (chainEnd != mMemory.mLiveOnEntry))
						chainEnd = ((MemoryDef)chainEnd).Defining;
				}
				for (let path in terminated)
				{
					if (mMemory.mTree.Dominates(chainEnd.mBlock, path.mClobber.mBlock))
						clobbers.Add(path);
				}
			}
			if (!clobbers.IsEmpty)
				return GetLowest(clobbers);

			current = (MemoryPhi)chainEnd;
			searches.Clear();
			for (let index in paused)
				AddSearches(current, searches, index);
			paused.Clear();
		}
	}

	MemoryAccess FindClobber(MemoryAccess start)
	{
		if (mLimit == 0)
			mLimit = 1;
		let first = (start is MemoryUse) ? ((MemoryUse)start).Defining : start;
		DefPath path = .() { mLocation = mStartLocation, mLast = first };
		if (Walk(ref path))
			return path.mLast;
		return OptimizePhi((MemoryPhi)path.mLast, mStartLocation);
	}
}

/// Optimizes all uses in one walk over the dominator tree. A stack holds the definitions that dominate the current
/// place, and for each location how far down it was already searched.
class UseOptimizer
{
	struct LocationInfo
	{
		/// States of the counters when the entry was last used.
		public int mStackEpoch, mPopEpoch;
		/// No clobber lies between this and the last kill.
		public int mLowerBound;
		public BasicBlock mLowerBoundBlock;
		/// Index of the clobber that was found last.
		public int mLastKill;
		public bool mIsLastKillValid;
	}

	readonly MemorySSA mMemory;
	AAQuery mQuery ~ delete _;
	/// Separate from the one of the graph, which may be in use.
	MemorySSAWalker mWalker ~ delete _;
	List<MemoryAccess> mStack = new .() ~ delete _;
	Dictionary<MemoryLocOrCall, LocationInfo> mLocations = new .() ~ delete _;
	int mStackEpoch = 1, mPopEpoch = 1;

	public this(MemorySSA memory)
	{
		mMemory = memory;
		mQuery = new .(memory.mAA);
		mWalker = new .(memory);
	}

	public void Run()
	{
		mStack.Add(mMemory.mLiveOnEntry);
		let work = scope List<DomTreeNode<BasicBlock>>();
		work.Add(mMemory.mTree.mRootNode);
		while (!work.IsEmpty)
		{
			let node = work.PopBack();
			RunOnBlock(node.mBlock);
			for (int i = node.mChildren.Count - 1; i >= 0; i--)
				work.Add(node.mChildren[i]);
		}
	}

	void RunOnBlock(BasicBlock block)
	{
		let accesses = mMemory.GetBlock(block);
		if (accesses == null)
			return;
		let tree = mMemory.mTree;
		while (true)
		{
			let back = mStack.Back.mBlock;
			if (tree.Dominates(back, block))
				break;
			while (mStack.Back.mBlock == back)
				mStack.PopBack();
			mPopEpoch++;
		}

		for (var access = accesses.mFirst; access != null; access = access.mNext)
		{
			let use = access as MemoryUse;
			if (use == null)
			{
				mStack.Add(access);
				mStackEpoch++;
				continue;
			}
			if (use.IsOptimized)
				continue;
			let what = MemoryLocOrCall(use.mInst);
			LocationInfo* info;
			if (mLocations.TryAdd(what, ?, out info))
				*info = default;
			if (info.mPopEpoch != mPopEpoch)
			{
				// Something was popped, so the bounds may refer to definitions that are gone.
				info.mPopEpoch = mPopEpoch;
				info.mStackEpoch = mStackEpoch;
				if ((info.mLowerBoundBlock != null) && (info.mLowerBoundBlock != block) && !tree.Dominates(info.mLowerBoundBlock, block))
				{
					info.mLowerBound = 0;
					info.mLowerBoundBlock = mStack[0].mBlock;
					info.mIsLastKillValid = false;
				}
			}
			else
				info.mStackEpoch = mStackEpoch;
			if (!info.mIsLastKillValid)
			{
				info.mLastKill = mStack.Count - 1;
				info.mIsLastKillValid = true;
			}

			int upper = mStack.Count - 1;
			if (upper - info.mLowerBound > mMemory.mCheckLimit)
			{
				info.mIsLastKillValid = false;
				continue;
			}
			bool found = false;
			while (upper > info.mLowerBound)
			{
				let def = mStack[upper] as MemoryDef;
				if (def == null)
				{
					let result = mWalker.GetClobber(use, mQuery, false, false);
					while (mStack[upper] != result)
						upper--;
					found = true;
					break;
				}
				if (MemorySSA.Clobbers(def, use, what, mQuery))
				{
					found = true;
					break;
				}
				upper--;
			}
			if (found || (upper < info.mLastKill))
				info.mLastKill = upper;
			use.SetOptimized(mStack[info.mLastKill]);
			info.mLowerBound = mStack.Count - 1;
			info.mLowerBoundBlock = block;
		}
	}
}

/// print<memoryssa> and print<memoryssa-walker>.
class MemorySSAPrinterPass : FunctionPass
{
	readonly bool mWalk, mOptimizeUses;
	public override bool IsRequired => true;

	public this(bool walk, bool optimizeUses)
	{
		mWalk = walk;
		mOptimizeUses = optimizeUses;
	}

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		let memory = analyses.Get<MemorySSA>(func);
		if (mOptimizeUses)
			memory.EnsureOptimizedUses();
		let text = scope String();
		text.AppendF("MemorySSA {}for function: {}\n", mWalk ? "(walker) " : "", func.Name);
		memory.Print(text, mWalk);
		Console.Error.Write(text);
		return .All();
	}
}

/// verify<memoryssa>
class MemorySSAVerifierPass : FunctionPass
{
	public override bool IsRequired => true;

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		analyses.Get<MemorySSA>(func).Verify();
		return .All();
	}
}
